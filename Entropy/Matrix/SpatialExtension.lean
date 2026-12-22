import Entropy.Matrix.LiftSpatial
import Entropy.Matrix.LocalEigen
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

variable {G : Type} [Group G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))



def spectralGenerates (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  ∀ b : H →L[ℂ] H, (∀ g (x : homogeneousSpace M ξ (d g)), x.val*b = b*x.val) →
    b ∈ M.commutant

theorem spectral_maps (hx : spectralGenerates d M ξ)
    (F : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (h : ∀ g (x : homogeneousSpace M ξ (d g)), F x.val ∈ N)
    {a : H →L[ℂ] H} (ha : a ∈ M) : F a ∈ N := by
  rw [← commutant_commutant N,mem_commutant_iff]
  intro b hb
  have k : F.symm b ∈ M.commutant := by
    apply hx
    intro g x
    apply F.injective
    change F (x.val*F.symm b) = F (F.symm b*x.val)
    rw [map_mul,map_mul,F.apply_symm_apply]
    exact mem_commutant_iff.mp hb _ (h g x)
  have e := congrArg F (mem_commutant_iff.mp k _ ha)
  rw [map_mul,map_mul,F.apply_symm_apply] at e
  exact e.symm

theorem spatial_extension (hd : Function.Injective d)
    (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)
    (hx : spectralTotal d M ξ) (hy : spectralTotal d N η)
    (hm : liftMultiplication d L (fun _ _ => 1))
    (hM : spectralGenerates d M ξ) (hN : spectralGenerates d N η) :
    ∃ W : H ≃ₗᵢ[ℂ] K, W ξ = η ∧ (∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ N) ∧
      (∀ a : (stateCentralizer M ξ).toStarSubalgebra, W.conjStarAlgEquiv a.val = (θ a).val) ∧
      ∀ g (x : homogeneousSpace M ξ (d g)), W.conjStarAlgEquiv x.val = ((L g).T x).val := by
  obtain ⟨W,hW,e⟩ := lift_spatial d L hd hφ hx hy hm
  refine ⟨W,hW,?_,fun a => (e 1 (centralAt d a)).trans (lift_at_one d L hm a),e⟩
  have h₁ (g) (x : homogeneousSpace M ξ (d g)) : W.conjStarAlgEquiv x.val ∈ N := by
    rw [e]
    exact (show stateEigen N η (d g) _ from ((L g).T x).property).1
  have h₂ (g) (y : homogeneousSpace N η (d g)) : W.conjStarAlgEquiv.symm y.val ∈ M := by
    obtain ⟨x,rfl⟩ := (L g).T.surjective y
    rw [← e,W.conjStarAlgEquiv.symm_apply_apply]
    exact (show stateEigen M ξ (d g) _ from x.property).1
  intro a
  refine ⟨spectral_maps d hM _ h₁,fun h => ?_⟩
  have k := spectral_maps d hN _ h₂ h
  rwa [W.conjStarAlgEquiv.symm_apply_apply] at k

end
end Entropy
