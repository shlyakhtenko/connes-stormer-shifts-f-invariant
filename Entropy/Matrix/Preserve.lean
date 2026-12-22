import Entropy.Matrix.Dense

namespace Entropy
open Filter Finset
open scoped InnerProductSpace
noncomputable section
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (s : ModularModel M H) {I : Type} [Fintype I] [DecidableEq I]
  (a : LabelPartition I M)

def partitionAverage : Channel M M := (homChannel (labelHom a)).comp (averageChannel s a)

theorem average_on_atom (x : M) (i : I) :
    a.atom i * partitionAverage s a x =
      vectorEval s (unitOrState s (s.act (a.atom i) s.ξ)) x • a.atom i := by
  change a.atom i * (∑ j, vectorEval s (unitOrState s (s.act (a.atom j) s.ξ)) x • a.atom j) = _
  rw [Finset.mul_sum,sum_eq_single i]
  · rw [mul_smul_comm,a.ortho,if_pos rfl]
  · intro j _ h
    rw [mul_smul_comm,a.ortho,if_neg (Ne.symm h),smul_zero]
  · simp

theorem average_integral (x : M) (i : I) (hc : Commute (a.atom i) x) :
    vectorEval s s.ξ (a.atom i * partitionAverage s a x) =
      vectorEval s s.ξ (a.atom i * x) := by
  let p := a.atom i
  have he : vectorEval s s.ξ p = ⟪s.act p s.ξ,s.act p s.ξ⟫_ℂ := by
    rw [← s.adjoint,← s.mul]
    unfold p
    rw [a.adj,a.ortho,if_pos rfl]
    rfl
  rw [average_on_atom,map_smul,smul_eq_mul,mul_comm,he,unitOrState_weight]
  rw [← s.adjoint,← s.mul,← s.mul]
  unfold p
  rw [a.adj,hc.eq, mul_assoc,a.ortho,if_pos rfl,← hc.eq]
  rfl

theorem average_coarse (x b : M) (hc : ∀ i, Commute (a.atom i) x)
    (hb : ∀ i, b * a.atom i = a.atom i ∨ b * a.atom i = 0) :
    vectorEval s s.ξ (b * partitionAverage s a x) = vectorEval s s.ξ (b * x) := by
  have he : b = ∑ i, b * a.atom i := by rw [← Finset.mul_sum,a.total,mul_one]
  rw [he,Finset.sum_mul,Finset.sum_mul,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rcases hb i with h|h
  · rw [h,average_integral s a x i (hc i)]
  · rw [h,zero_mul,zero_mul]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) {G : Type} [Group G] {T : AlgebraData}
  {δ : Finset G → Type} [∀ A, Fintype (δ A)] [∀ A, DecidableEq (δ A)]

theorem partition_generating
    (S : TensorSystem G T) (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M)
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (b : ∀ A, LabelPartition (δ A) M)
    (t : ∀ A, Channel (sumAlgebra (fun _ : δ A => Unit)) (S.block A).toAlgebraData)
    (ht : ∀ A y, restrictChannel S φ A (t A y) = labelHom (b A) y)
    (normal : ∀ x y : H, ∃ w : X, ∀ z : M, inner ℂ x (s.act z y) = e.symm z w)
    (central : ∀ A i x, Commute ((b A).atom i) x)
    (nested : ∀ A B, A ⊆ B → ∀ i j, (b A).atom i * (b B).atom j = (b B).atom j ∨
      (b A).atom i * (b B).atom j = 0)
    (sep : ∀ x : M, (∀ A i, vectorEval s s.ξ ((b A).atom i * x) = 0) → x = 0) :
    Generating e S α φ := by
  classical
  apply generating_of_separation e S α φ he (fun A => (t A).comp (averageChannel s (b A)))
  intro x hx
  apply sep
  intro A i
  obtain ⟨w,hw⟩ := normal (s.act (star ((b A).atom i)) s.ξ) s.ξ
  have hw' (z : M) : vectorEval s s.ξ ((b A).atom i * z) = e.symm z w := by
    change ⟪s.ξ,s.act _ s.ξ⟫_ℂ = _
    rw [s.mul,← hw,← s.adjoint,star_star]
  rw [hw']
  apply hx w
  change ∀ᶠ B in atTop, ∀ z : M, e.symm
    (restrictChannel S φ B (t B (averageChannel s (b B) z))) w = e.symm z w
  filter_upwards [eventually_ge_atTop A] with B hB
  intro z
  rw [ht,← hw',← hw']
  exact average_coarse s (b B) z _ (fun j => central B j z) (nested A B hB i)

end
end Entropy
