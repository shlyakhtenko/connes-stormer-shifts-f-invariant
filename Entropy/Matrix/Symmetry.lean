import Entropy.Matrix.SSA
import Entropy.Matrix.GeneratingLimit

namespace Entropy
open Matrix Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem action_pair_symmetric (s : PairActions M H) (J : H → H)
    (hj : ∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ)
    (hi : ∀ x, J (J x) = x)
    (hr : ∀ a, J (s.left (star a) s.ξ) = s.right a s.ξ)
    (a b : M) : (actionPairing s).form a b = (actionPairing s).form b a := by
  have he (x y : M) : (actionPairing s).form x y =
      ⟪s.left (star x) s.ξ,J (s.left (star y) s.ξ)⟫_ℂ := by
    rw [hr,← s.left_star,star_star]
    rfl
  rw [he,he b a,← hj (J (s.left (star b) s.ξ)) (s.left (star a) s.ξ),hi]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]
  (p : VectorPairing M H) (symm : ∀ a b, p.form a b = p.form b a)
  (u : Channel (fullMatrix ι) M) (v : Channel (fullMatrix κ) M)

include symm in
theorem joint_exchange :
    (jointDensity p u v).matrix = (relabel (Equiv.prodComm ι κ) (jointDensity p v u)).matrixᵀ := by
  ext ⟨i,j⟩ ⟨a,b⟩
  exact symm (u (single a i 1)) (v (single j b 1))

include symm in
theorem joint_entropy_exchange :
    vonEntropy (jointDensity p u v) = vonEntropy (jointDensity p v u) := by
  rw [← relabel_entropy (Equiv.prodComm ι κ) (jointDensity p v u)]
  rw [← entropy_padded (jointDensity p u v) 0,← entropy_padded (relabel _ _) 0,
    joint_exchange p symm u v,charpoly_transpose]

include symm in
theorem marginal_entropy_exchange :
    vonEntropy (marginalB (jointDensity p u v)) =
      vonEntropy (marginalA (jointDensity p v u)) := by
  have he : (marginalB (jointDensity p u v)).matrix =
      (marginalA (jointDensity p v u)).matrixᵀ := by
    ext i j
    rw [marginalB_entry,transpose_apply,marginalA_entry]
    apply Finset.sum_congr rfl
    intro a _
    exact symm (u (single a a 1)) (v (single i j 1))
  rw [← entropy_padded (marginalB _) 0,← entropy_padded (marginalA _) 0,he,charpoly_transpose]

def matrixSiteEntropy := vonEntropy (marginalA (jointDensity p u u))

include symm in
theorem joint_conditional_difference :
    conditionalEntropy (jointDensity p u v) =
      vonEntropy (jointDensity p u v) - matrixSiteEntropy p v := by
  unfold conditionalEntropy matrixSiteEntropy
  rw [marginal_entropy_exchange p symm u v,pairing_fixed_left p v u v]

variable {G : Type} [Group G] {T : AlgebraData} (S : TensorSystem G T)
  {δ : Finset G → Type} [∀ U, Fintype (δ U)] [∀ U, DecidableEq (δ U)]
  [∀ U, Nonempty (δ U)]
  (c : ∀ U, Matrix (δ U) (δ U) ℂ ≃⋆ₐ[ℂ] S.block U) (φ : Channel T M)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

include symm in
theorem pairing_limits (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
    (α : G →* (M ≃⋆ₐ[ℂ] M)) (hg : Generating e S α φ)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x) :
    let w := matrixRestriction S c φ
    Tendsto (fun U => vonEntropy (jointDensity p u (w U)) - matrixSiteEntropy p (w U))
      atTop (𝓝 (sInf (matrixTestValues p u))) ∧
    Tendsto (fun U => vonEntropy (jointDensity p (w U) u) - matrixSiteEntropy p (w U))
      atTop (𝓝 (sInf (matrixTestValues p u))) := by
  dsimp only
  have h := generating_matrix_limit S c φ e α hg p u hn
  simp_rw [joint_conditional_difference p symm] at h
  refine ⟨h,?_⟩
  simp_rw [joint_entropy_exchange p symm _ u]
  exact h

end
end Entropy
