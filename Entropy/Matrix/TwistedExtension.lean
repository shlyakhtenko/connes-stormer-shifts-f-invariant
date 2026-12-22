import Entropy.Matrix.PhaseCharacter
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

variable {G : Type} [CommGroup G] (d : G →* ℝ)
  (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)


variable [Nontrivial K] {J : Type} [Group J] {l : Filter J} [l.NeBot]
    (hf : ∀ a ∈ stateCentralizer N η, a ∈ (stateCentralizer N η).commutant →
      ∃ c : ℂ, a = c • (1 : K →L[ℂ] K))
    (hp : ∀ g, 0 < d g) (hξ : ξ ≠ 0)
    (U : J →* H ≃ₗᵢ[ℂ] H) (V : J →* K ≃ₗᵢ[ℂ] K)
    (hU : ∀ i, U i ξ = ξ) (hV : ∀ i, V i η = η)
    (hn : ∀ i a, a ∈ M ↔ (U i).conjStarAlgEquiv a ∈ M)
    (hn' : ∀ i a, a ∈ N ↔ (V i).conjStarAlgEquiv a ∈ N)
    (he : ∀ i (a : (stateCentralizer M ξ).toStarSubalgebra),
      centralGraph _ _ θ ((U i).conjStarAlgEquiv a.val) ((V i).conjStarAlgEquiv (θ a).val))
    (hα : asymptoticAction l M ξ U) (hβ : asymptoticAction l N η V)

include hφ hf hp hξ hU hV hn hn' he hα hβ in
theorem twisted_extension [Nontrivial H]
    (hs : ∀ b ∈ stateCentralizer M ξ, b ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, b = c • (1 : H →L[ℂ] H))
    (hsep : ∀ b ∈ M, b ξ = 0 → b = 0)
    (h : ∀ g, matchedCorner M ξ N η θ (d g))
    (hd : Function.Injective d)
    (hx : spectralTotal d M ξ) (hy : spectralTotal d N η)
    (hM : spectralGenerates d M ξ) (hN : spectralGenerates d N η) :
    ∃ (W : H ≃ₗᵢ[ℂ] K) (χ : J →* (G →* Circle)),
      W ξ = η ∧ (∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ N) ∧
      (∀ a : (stateCentralizer M ξ).toStarSubalgebra, W.conjStarAlgEquiv a.val = (θ a).val) ∧
      phaseIntertwines d U V W (fun i g => χ i g) M ξ ∧
      ∀ g (y : homogeneousSpace N η (d g)), ∃ x : homogeneousSpace M ξ (d g),
        W.conjStarAlgEquiv x.val = y.val := by
  obtain ⟨T,hm⟩ := coherent_lifts d hφ hf hp hξ U V hU hV hn hn' he hα hβ hs hsep h
  obtain ⟨W,hw,hm',he',hT⟩ := spatial_extension d T hd hφ hx hy hm hM hN
  have hu (g) := matched_frame M ξ N η θ hs hsep (hp g).ne' (h g)
  choose c hnorm hc using fun i g =>
    lift_translate (T g) hf (hp g).ne' (hu g) (U i) (V i) (hU i) (hV i) (hn i) (hn' i) (he i)
  let z : J → G → Circle := fun i g => ⟨c i g,mem_sphere_zero_iff_norm.mpr (hnorm i g)⟩
  have k : phaseIntertwines d U V W (fun i g => (z i g)⁻¹) M ξ := by
    intro i g x hx'
    let u : homogeneousSpace M ξ (d g) := ⟨x,hx'⟩
    let v := translateEigen (U i) (hU i) (hn i) u
    change (V i).conjStarAlgEquiv (W.conjStarAlgEquiv u.val) =
      (↑((z i g)⁻¹) : ℂ) • W.conjStarAlgEquiv v.val
    unfold v
    rw [hT,hT,hc i g u]
    change _ = ((↑((z i g)⁻¹) : ℂ)) • ((z i g : ℂ) • _)
    rw [smul_smul,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_smul]
  obtain ⟨χ,hχ⟩ := phase_hom d U V W _ hu k hU hn
  refine ⟨W,χ,hw,hm',he',?_,?_⟩
  · intro i g x hx'
    dsimp only
    rw [hχ]
    exact k i g x hx'
  · intro g y
    obtain ⟨x,rfl⟩ := (T g).T.surjective y
    exact ⟨x,hT g x⟩

end
end Entropy
