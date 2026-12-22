import Entropy.Matrix.EventualPhase
namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}


variable {I : Type} {l : Filter I} (D : I → H →L[ℂ] H)


def spansProduct (M : VonNeumannAlgebra H) (ξ : H) (S : Set (H →L[ℂ] H)) :=
  S ⊆ M ∧ ∀ P : (H →L[ℂ] H) → Prop, P 1 → (∀ a b, P a → P b → P (a*b)) →
    (∀ a ∈ S, P a) →
    (∀ Q : Submodule ℂ H, (∀ a, P a → a ξ ∈ Q) → Dense (Q : Set H)) ∧
      ∀ b, (∀ a, P a → a*b = b*a) → b ∈ M.commutant

variable {S : Set (H →L[ℂ] H)} (hs : spansProduct M ξ S)

include hs in
theorem product_maps (F : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (h : ∀ a ∈ S, F a ∈ N) {a : H →L[ℂ] H} (ha : a ∈ M) : F a ∈ N := by
  rw [← commutant_commutant N,mem_commutant_iff]
  intro b hb
  have hP := hs.2 (fun x => F x ∈ N) (by dsimp only; rw [map_one]; exact N.one_mem)
    (fun x y hx hy => by dsimp only; rw [map_mul]; exact N.mul_mem hx hy) h
  have k : F.symm b ∈ M.commutant := by
    apply hP.2
    intro x hx
    apply F.injective
    change F (x*F.symm b) = F (F.symm b*x)
    rw [map_mul,map_mul,F.apply_symm_apply]
    exact mem_commutant_iff.mp hb _ hx
  have e := congrArg F (mem_commutant_iff.mp k _ ha)
  rw [map_mul,map_mul,F.apply_symm_apply] at e
  exact e.symm

include hs in
theorem product_phase_unitary [l.NeBot]
    (hu : ∀ i, D i ∈ unitary (H →L[ℂ] H)) (hc : ∀ i, D i ∈ stateCentralizer M ξ)
    (h : ∀ a ∈ S, ∃ z, eventualPhase l D a z) :
    ∃ W : H ≃ₗᵢ[ℂ] H, W ξ = ξ ∧ (∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ M) ∧
      ∀ a ∈ M, ∀ z, eventualPhase l D a z → W.conjStarAlgEquiv a = (z : ℂ) • a := by
  have one : eventualPhase l D 1 1 := Eventually.of_forall (by intro i; simp)
  have ht : phaseTotal l D M ξ := by
    have k := hs.2 (fun x => x ∈ M ∧ ∃ z, eventualPhase l D x z)
      ⟨M.one_mem,1,one⟩ (by
        rintro a b ⟨ha,z,hz⟩ ⟨hb,w,hw⟩
        exact ⟨M.mul_mem ha hb,z*w,eventualPhase.mul D hz hw⟩)
      (fun a ha => ⟨hs.1 ha,h a ha⟩)
    intro Q hQ
    exact k.1 Q (by rintro a ⟨ha,z,hz⟩; exact hQ a ha z hz)
  obtain ⟨W,hW⟩ := phase_unitary D hu hc ht
  have e (a) (ha : a ∈ M) (z) (hz : eventualPhase l D a z) :
      W.conjStarAlgEquiv a = (z : ℂ) • a := by
    let F := W.toContinuousLinearEquiv.toContinuousLinearMap
    let A := F.comp a
    let B := ((z : ℂ) • a).comp F
    let P := LinearMap.ker (A-B).toLinearMap
    have hd : Dense (P : Set H) := by
      apply ht
      intro b hb w hw
      change W ((a*b) ξ) - (z : ℂ) • a (W (b ξ)) = 0
      rw [hW _ (M.mul_mem ha hb) _ (eventualPhase.mul D hz hw),hW b hb w hw,Circle.coe_mul,
        map_smul,smul_smul,ContinuousLinearMap.mul_apply,sub_self]
    ext y
    have k := closure_minimal (show (P : Set H) ⊆ {v | A v = B v} from
      fun _ hv => sub_eq_zero.mp hv) (isClosed_eq A.continuous B.continuous) (hd (W.symm y))
    change W (a (W.symm y)) = (z : ℂ) • a (W (W.symm y)) at k
    rw [W.apply_symm_apply] at k
    exact k
  refine ⟨W,by simpa using hW 1 M.one_mem 1 one,?_,e⟩
  have k (a) (ha : a ∈ S) : W.conjStarAlgEquiv a ∈ M := by
    obtain ⟨z,hz⟩ := h a ha
    rw [e a (hs.1 ha) z hz]
    exact M.toStarSubalgebra.smul_mem (hs.1 ha) _
  have k' (a) (ha : a ∈ S) : W.conjStarAlgEquiv.symm a ∈ M := by
    obtain ⟨z,hz⟩ := h a ha
    have eq : W.conjStarAlgEquiv ((↑(z⁻¹) : ℂ) • a) = a := by
      rw [map_smul,e a (hs.1 ha) z hz,smul_smul,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_smul]
    rw [show W.conjStarAlgEquiv.symm a = (↑(z⁻¹) : ℂ) • a from W.conjStarAlgEquiv.symm_apply_eq.mpr eq.symm]
    exact M.toStarSubalgebra.smul_mem (hs.1 ha) _
  intro a
  refine ⟨product_maps hs _ k,fun ha => ?_⟩
  have hh := product_maps hs _ k' ha
  rwa [W.conjStarAlgEquiv.symm_apply_apply] at hh

end
end Entropy
