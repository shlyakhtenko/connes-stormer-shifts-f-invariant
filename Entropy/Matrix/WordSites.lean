import Entropy.Matrix.Lift

namespace Entropy
open Matrix Finset
noncomputable section
variable {G K : Type} [Group G] [DecidableEq G] [Fintype K] [DecidableEq K] [Nonempty K]
  {T M : AlgebraData} (S : TensorSystem G T)
  (a : LabelPartition K S.base.toAlgebraData) (A : Finset G)
  (v : Channel (fullMatrix (Config A K)) (S.block A).toAlgebraData)
  (hv : ∀ i j, S.incl A (v (single i j 1)) =
    tensorWord (localUnits S.site S.commute (labelChannel a)) i j)

omit [Nonempty K] in
include hv in
theorem site_word_product (g : G) (hg : g ∈ A) (i : K) (w : Config A K) :
    localSite S A g (a.atom i) * v (single w w 1) =
      if i = w ⟨g,hg⟩ then v (single w w 1) else 0 := by
  apply S.embeds A
  rw [map_mul,local_site_apply,if_pos hg,hv,apply_ite (S.incl A),hv,map_zero]
  unfold tensorWord
  rw [← Finset.mul_noncommProd_erase A hg]
  let m := localUnits S.site S.commute (labelChannel a)
  have he : wordEntry m w w g = S.site g (a.atom (w ⟨g,hg⟩)) := by
    rw [wordEntry,dif_pos hg]
    change S.site g (labelChannel a (single _ _ 1)) = _
    rw [label_single,if_pos rfl]
  rw [he,← mul_assoc,← map_mul,a.ortho]
  split <;> simp

variable (hs : Function.Surjective (labelChannel a))
  (hd : Fintype.card (PairsOf (id : K → K)) = Module.finrank ℂ S.base)

include hs hd in
theorem local_partition_map (b : LabelPartition (Config A K) M)
    (P : G → K → M) (hp : ∀ g (hg : g ∈ A) i w,
      P g i * b.atom w = if i = w ⟨g,hg⟩ then b.atom w else 0) :
    ∃ (f : S.block A →⋆ₐ[ℂ] M)
      (t : MatrixRetract (S.block A).toAlgebraData (Config A K)),
      (∀ i j, S.incl A (t.project (single i j 1)) =
        tensorWord (localUnits S.site S.commute (labelChannel a)) i j) ∧
      (∀ y, f (t.project y) = labelChannel b y) ∧
      ∀ g, g ∈ A → ∀ i, f (localSite S A g (a.atom i)) = P g i := by
  obtain ⟨v,hv⟩ := block_channel S (labelChannel a) A
  have law := block_word_law id S (labelChannel a) (label_blocks a) v hv
  have sur := block_surjective S (labelChannel a) v hv id (label_blocks a) hs
  have dim : Fintype.card (PairsOf (labels (U := A) (id : K → K))) =
      Module.finrank ℂ (S.block A) := by rw [pair_count,hd,S.dimension]
  obtain ⟨f,hf⟩ := label_lift v law sur dim b
  obtain ⟨j,_,hj⟩ := pinch_section _ v law sur dim
  refine ⟨f,⟨v,homChannel j,hj⟩,hv,hf,?_⟩
  intro g hg i
  have he (w : Config A K) : f (v (single w w 1)) = b.atom w := by
    rw [hf,label_single,if_pos rfl]
  have eq (w : Config A K) :
      f (localSite S A g (a.atom i)) * b.atom w = P g i * b.atom w := by
    rw [hp g hg,← he,← map_mul,site_word_product S a A v hv g hg,apply_ite f,map_zero]
  have h := Finset.sum_congr (s₁ := univ) rfl (fun w _ => eq w)
  rwa [← Finset.mul_sum,← Finset.mul_sum,b.total,mul_one,mul_one] at h

end
end Entropy
