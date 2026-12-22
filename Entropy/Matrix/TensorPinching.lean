import Entropy.Matrix.WordExtension
import Entropy.Matrix.LabelFamily

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T M : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

omit [Nontrivial T] in
theorem channel_continuous (u : Channel T M) : Continuous u := by
  exact (u.cp.toLinearMap.mkContinuous 1 (fun x => by
    rw [one_mul]; exact channel_contraction u x)).continuous

theorem word_channel_unique (φ ψ : Channel T M)
    (h : ∀ A (i k : Config A I),
      φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      ψ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) :
    ∀ x, φ x = ψ x := by
  have hd : Dense (localElements S) := S.dense
  intro x
  refine hd.denseRange_val.induction_on (p := fun y => φ y = ψ y) x
    (isClosed_eq (channel_continuous φ) (channel_continuous ψ)) ?_
  rintro ⟨y,hy⟩
  obtain ⟨A,a,rfl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨w,hw⟩ := full_block_equiv S b A
  obtain ⟨X,rfl⟩ := w.surjective a
  change φ (S.incl A (w X)) = ψ (S.incl A (w X))
  clear hy
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,hx,hy]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,map_smul,hw,h]

variable [Fintype K] [DecidableEq K] (r : I → K)

theorem tensor_pinching :
    let s := localUnits S.site S.commute (baseHom S b)
    ∃ P : Channel T T,
      (∀ A (i k : Config A I), P (tensorWord s i k) = tensorWord (labelUnits r S b) i k) ∧
      (∀ x, P (P x) = P x) ∧ ∀ g x, P (S.shift g x) = S.shift g (P x) := by
  intro s
  choose inc hw using tensor_channel_exists S.site S.commute
    ((baseHom S b).comp (labelPinching r))
  let ψ := homChannel (A := T) (B := T) (StarAlgHom.id ℂ T)
  let v := tensorFamily (labelUnits r S b) inc hw ψ
  obtain ⟨P,hP⟩ := word_channel_extension S b v.ch (fun h e i k => v.left h e i k)
  have he (A) (i k : Config A I) : P (tensorWord s i k) = tensorWord (labelUnits r S b) i k :=
    (hP A i k).trans (hw A i k)
  refine ⟨P,he,?_,?_⟩
  · apply word_channel_unique S b (P.comp P) P
    intro A i k
    rw [channel_comp_apply,he,label_word_apply]
    split
    · rw [he,label_word_apply,if_pos (by assumption)]
    · rw [map_zero]
  · intro g
    let σ := homChannel (A := T) (B := T) (S.shift g)
    apply word_channel_unique S b (P.comp σ) (σ.comp P)
    intro A i k
    change P (S.shift g (tensorWord s i k)) = S.shift g (P (tensorWord s i k))
    rw [← tensorWord_shift s (Equiv.mulLeft g) (S.shift g)
      (fun a x y => (S.shifted g a _).symm),he,he]
    exact tensorWord_shift (labelUnits r S b) (Equiv.mulLeft g) (S.shift g)
      (fun a x y => (S.shifted g a _).symm) A i k

end
end Entropy
