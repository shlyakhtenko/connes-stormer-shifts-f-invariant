import Entropy.Matrix.LocalTests
import Entropy.Matrix.MatrixSwaps

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {G H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (M : VonNeumannAlgebra H) (ξ : H) (D : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer D η).toStarSubalgebra)
  (W : G → VonNeumannAlgebra K)

variable (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
  (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)

theorem test_unitary (b : (stateCentralizer D η).toStarSubalgebra)
    (hb : b.val ∈ unitary (K →L[ℂ] K)) :
    π (centralElement M ξ (θ.symm b)) ∈ unitary (L →L[ℂ] L) := by
  have h₁ : star b * b = 1 := Subtype.ext hb.1
  have h₂ : b * star b = 1 := Subtype.ext hb.2
  have e₁ : star (θ.symm b) * θ.symm b = 1 := by rw [← map_star,← map_mul,h₁,map_one]
  have e₂ : θ.symm b * star (θ.symm b) = 1 := by rw [← map_star,← map_mul,h₂,map_one]
  let a := centralElement M ξ (θ.symm b)
  have ha : star a * a = 1 := Subtype.ext (congrArg
    (fun c : (stateCentralizer M ξ).toStarSubalgebra => c.val) e₁)
  have ha' : a * star a = 1 := Subtype.ext (congrArg
    (fun c : (stateCentralizer M ξ).toStarSubalgebra => c.val) e₂)
  change π a ∈ unitary _
  exact ⟨by rw [← map_star,← map_mul,ha,map_one],by rw [← map_star,← map_mul,ha',map_one]⟩

variable {J : Type} [Fintype J] [DecidableEq J] [DecidableEq G]

theorem flip_test (d : G → Matrix J J ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (f : G → Matrix J J ℂ →⋆ₐ[ℂ] (L →L[ℂ] L))
    (hd : ∀ x, representsFactor (W x) (d x))
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    (t : J → J → ℝ) (he : ∀ x i k, stateEigen D η (t i k) (siteUnit (d x) i k))
    (x y : G) (hxy : x ≠ y)
    (hr : ∀ b : (stateCentralizer D η).toStarSubalgebra, b.val = blockFlip (d x) (d y) →
      ρ b = blockFlip (f x) (f y)) :
    ∃ j : LocalTest M ξ D η θ W, ↑j.support ⊆ ({x,y} : Set G) ∧
      testLeft M ξ D η θ W π j ∈ unitary (L →L[ℂ] L) ∧
      testRight M ξ D η θ W ρ j = blockFlip (f x) (f y) := by
  let b : (stateCentralizer D η).toStarSubalgebra :=
    ⟨_,blockFlip_central (d x) (d y) D η t (he x) (he y)⟩
  have hc (i k l m) : Commute (siteUnit (d x) i k) (siteUnit (d y) l m) :=
    mem_commutant_iff.mp (hs y x hxy.symm ((hd y _).mpr ⟨_,rfl⟩)) _ ((hd x _).mpr ⟨_,rfl⟩)
  let F : Finset G := {x,y}
  have hb : (θ (θ.symm b)).val ∈ sitesJoin W F := by
    rw [θ.apply_symm_apply]
    apply (sitesJoin W F).toStarSubalgebra.sum_mem
    intro i _
    apply (sitesJoin W F).toStarSubalgebra.sum_mem
    intro k _
    exact (sitesJoin W F).mul_mem
      ((sitesJoin_le W).mp le_rfl x (by simp [F]) ((hd x _).mpr ⟨_,rfl⟩))
      ((sitesJoin_le W).mp le_rfl y (by simp [F]) ((hd y _).mpr ⟨_,rfl⟩))
  refine ⟨⟨F,θ.symm b,hb⟩,?_,test_unitary M ξ D η θ π b (blockFlip_unitary _ _ hc),?_⟩
  · change (↑F : Set G) ⊆ _
    simp [F]
  change ρ (θ (θ.symm b)) = _
  rw [θ.apply_symm_apply,hr b rfl]

end
end Entropy
