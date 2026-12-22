import Entropy.Matrix.LabelPinching
import Entropy.Matrix.PinchedDensity

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] (r : I → K) {T M : AlgebraData} [Group G]
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

def labelUnits := localUnits S.site S.commute ((baseHom S b).comp (labelPinching r))

omit [DecidableEq G] in
theorem label_unit_apply (g : G) (i k : I) :
    (labelUnits r S b).unit g i k =
      if r i = r k then (localUnits S.site S.commute (baseHom S b)).unit g i k else 0 := by
  change S.site g (b (pinch r (single i k 1))) = _
  rw [pinch_single]
  split
  · rfl
  · rw [map_zero,map_zero]

theorem label_word_apply {A : Finset G} (i k : Config A I) :
    tensorWord (labelUnits r S b) i k =
      if labels r i = labels r k then
        tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0 := by
  split
  next h =>
    unfold tensorWord
    apply Finset.noncommProd_congr rfl
    intro g hg
    simp only [wordEntry,dif_pos hg,label_unit_apply,if_pos
      (show r (i ⟨g,hg⟩) = r (k ⟨g,hg⟩) from congrFun h ⟨g,hg⟩)]
  next h =>
    exact word_off _ r (fun g x y he => by rw [label_unit_apply,if_neg he]) i k h

theorem label_channel_family (φ : Channel T M) (α : G →* (M ≃⋆ₐ[ℂ] M))
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (u : ChannelFamily M (fun A : Finset G => Config A I))
    (hu : ∀ A i k, u.ch A (single i k 1) =
      φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) :
    ∃ v : ChannelFamily M (fun A : Finset G => Config A I),
      (∀ A X, v.ch A X = u.ch A (pinch (labels r) X)) ∧
      ∀ g, Translates v (Equiv.mulLeft g) (α g) := by
  obtain ⟨v,hv,ht⟩ := covariant_tensor_family S.site S.commute
    ((baseHom S b).comp (labelPinching r)) φ
  refine ⟨v,?_,fun g A => ⟨mapConfig (Equiv.mulLeft g) A,ht (Equiv.mulLeft g) (S.shift g)
    (α g) (fun a x => (S.shifted g a x).symm) (he g) A⟩⟩
  intro A X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,hx,hy]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,hv]
    change z • φ (tensorWord (labelUnits r S b) i k) = _
    rw [label_word_apply,pinch_single]
    split <;> simp [hu]

end
end Entropy
