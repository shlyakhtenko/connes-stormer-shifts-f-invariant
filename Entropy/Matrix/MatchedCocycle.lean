import Entropy.Matrix.LiftCocycle

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)

variable (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
    ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
  (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)

include hf hsep in
theorem matched_frame (ht : t ≠ 0) (h : matchedCorner M ξ N η θ t) :
    eigenFrame M ξ t := by
  obtain ⟨p,q,v,w,hv,hn,he,_,_,_,_,_,hp,_⟩ := h
  apply homogeneous_frame M ξ hf hsep ht hv hn
  rw [he]
  exact initial_support (congrArg Subtype.val hp) he

include hf hsep in
theorem matched_cocycle [Nontrivial H] [Nontrivial K] {G : Type} [Group G] (d : G →* ℝ)
    (hk : ∀ a ∈ stateCentralizer N η, a ∈ (stateCentralizer N η).commutant →
      ∃ c : ℂ, a = c • (1 : K →L[ℂ] K))
    (h : ∀ g, matchedCorner M ξ N η θ (d g)) :
    ∃ (L : ∀ g, HomogeneousLift M ξ N η θ (d g)) (a : G → G → ℂ),
      (∀ g h, ‖a g h‖ = 1) ∧ liftMultiplication d L a ∧
      ∀ g h k, a g h*a (g*h) k = a h k*a g (h*k) := by
  have hn (g : G) : d g ≠ 0 := ((Group.isUnit g).map d).ne_zero
  let L := fun g => Classical.choice (lift_exists M ξ N η θ hf hsep (hn g) (h g))
  exact ⟨L,phase_system d L hk (fun g => matched_frame M ξ N η θ hf hsep (hn g) (h g))⟩

theorem cocycle_unit {G : Type} [Group G] {a : G → G → ℂ}
    (hn : ∀ g h, ‖a g h‖ = 1)
    (ha : ∀ g h k, a g h*a (g*h) k = a h k*a g (h*k)) (g : G) :
    a 1 g = a 1 1 ∧ a g 1 = a 1 1 := by
  have nz (i j) : a i j ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];exact one_ne_zero)
  have h := ha 1 1 g
  have k := ha g 1 1
  simp only [one_mul,mul_one] at h k
  exact ⟨mul_right_cancel₀ (nz 1 g) h.symm,mul_right_cancel₀ (nz g 1) k⟩

end
end Entropy
