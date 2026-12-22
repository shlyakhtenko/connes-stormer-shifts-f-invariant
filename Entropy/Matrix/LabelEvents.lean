import Entropy.Matrix.LabelCommutation
import Entropy.Matrix.TensorPinching

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] {T : AlgebraData} (r : I → K)
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

def labelEvent {A : Finset G} (t : Config A K) : T :=
  ∑ i : Config A I, if labels r i = t then
    tensorWord (localUnits S.site S.commute (baseHom S b)) i i else 0

variable (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) =
    tensorWord (localUnits S.site S.commute (baseHom S b)) i k)

include hj in
omit [Nonempty I] [Fintype K] in
theorem label_event_matrix {A : Finset G} (t : Config A K) :
    j A (labelProjection (labels r) t) = labelEvent r S b t := by
  have h : labelProjection (labels r) t =
      ∑ i : Config A I, if labels r i = t then single i i (1 : ℂ) else 0 := by
    ext i k
    rw [Matrix.sum_apply,sum_eq_single i]
    · by_cases e : labels r i = t <;> simp [labelProjection,e,diagonal_apply,single_apply]
    · intro a _ ha
      split <;> simp [ha]
    · simp
  rw [h,map_sum,labelEvent]
  apply sum_congr rfl
  intro i _
  split <;> simp [hj]

variable (P : Channel T T) (hP : ∀ A (i k : Config A I),
  P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
    tensorWord (labelUnits r S b) i k)

include hj hP in
theorem pinching_on_block (A) (X) : P (j A X) = j A (pinch (labels r) X) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,hx,hy]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,map_smul,hj,hP,label_word_apply,pinch_single]
    split <;> simp [hj]

include hj hP in
theorem pinching_commutes_event (hd : Dense (⋃ A, Set.range (j A)))
    {A : Finset G} (t : Config A K) (x : T) : Commute (labelEvent r S b t) (P x) := by
  have hc := channel_continuous P
  rw [← label_event_matrix r S b j hj]
  let a := j A (labelProjection (labels r) t)
  refine hd.denseRange_val.induction_on (p := fun y => Commute a (P y)) x
    (isClosed_eq (show Continuous (fun y => a * P y) by fun_prop)
      (show Continuous (fun y => P y * a) by fun_prop)) ?_
  rintro ⟨y,hy⟩
  obtain ⟨B,X,rfl⟩ := Set.mem_iUnion.mp hy
  change Commute a (P (j B X))
  clear hy
  induction X using Matrix.induction_on' with
  | h_zero => simp only [map_zero]; exact Commute.zero_right _
  | h_add x y hx hy => rw [map_add,map_add]; exact hx.add_right hy
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,hj,hP,label_word_apply]
    apply Commute.smul_right
    split
    next h => exact label_commutes_word r _ j hj t i k h
    next => exact Commute.zero_right _

end
end Entropy
