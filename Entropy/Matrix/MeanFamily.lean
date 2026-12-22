import Entropy.Matrix.ChannelMean
import Entropy.Matrix.TwoSite
namespace Entropy
open Matrix Finset
noncomputable section
variable {G F I : Type} [DecidableEq G] {T M : AlgebraData}
theorem shift_two_words (s r : SiteUnits G F T) (g : G ≃ G) (θ : T ≃⋆ₐ[ℂ] T) (hs : ∀ a i j, r.unit (g a) i j = θ (s.unit a i j))
    (A : Finset G) (x y : Config A F) :
    tensorWord r (mapConfig g A x) (mapConfig g A y) = θ (tensorWord s x y) := by
  have hw (a : G) (ha : a ∈ A) :
      wordEntry r (mapConfig g A x) (mapConfig g A y) (g a) = θ (wordEntry s x y a) := by
    have hm : g a ∈ A.map g.toEmbedding := mem_map.mpr ⟨a,ha,rfl⟩
    simp only [wordEntry,dif_pos hm,dif_pos ha]
    change r.unit (g a) (x ((mapSite g A).symm (mapSite g A ⟨a,ha⟩)))
      (y ((mapSite g A).symm (mapSite g A ⟨a,ha⟩))) = _
    rw [Equiv.symm_apply_apply,hs]
  unfold tensorWord
  rw [Finset.map_noncommProd]
  have hm : (A.map g.toEmbedding).val.map (wordEntry r (mapConfig g A x) (mapConfig g A y)) =
      A.val.map (fun i => θ (wordEntry s x y i)) := by
    rw [Finset.map_val,Multiset.map_map]
    exact Multiset.map_congr rfl hw
  unfold Finset.noncommProd
  simp_rw [hm]


variable [Fintype F] [DecidableEq F] [Fintype I] [Nonempty I]
  (s : I → SiteUnits G F T) (w : I → ∀ A : Finset G, Channel (fullMatrix (Config A F)) T)
  (hw : ∀ i A x y, w i A (single x y 1) = tensorWord (s i) x y) (φ : Channel T M)

def meanFamily (hw : ∀ i A x y, w i A (single x y 1) = tensorWord (s i) x y) :
    ChannelFamily M (fun A : Finset G => Config A F) where
  ch A := channelMean (fun i => (tensorFamily (s i) (w i) (hw i) φ).ch A)
  split := mergeConfig
  assoc := merge_assoc
  left := by
    intro A B C h e x y
    simp only [channelMean_apply (A := fullMatrix (Config C F)) (B := M),
      channelMean_apply (A := fullMatrix (Config A F)) (B := M),← Finset.smul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    exact (tensorFamily (s i) (w i) (hw i) φ).left h e x y
  right := by
    intro A B C h e x y
    simp only [channelMean_apply (A := fullMatrix (Config C F)) (B := M),
      channelMean_apply (A := fullMatrix (Config B F)) (B := M),← Finset.smul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    exact (tensorFamily (s i) (w i) (hw i) φ).right h e x y

include hw in
theorem mean_family_units (A : Finset G) (x y : Config A F) :
    (meanFamily s w φ hw).ch A (single x y 1) =
      (Fintype.card I : ℝ)⁻¹ • ∑ i, φ (tensorWord (s i) x y) := by
  change channelMean (fun i => (tensorFamily (s i) (w i) (hw i) φ).ch A) _ = _
  rw [channelMean_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg φ (hw i A x y)

include hw in
theorem mean_family_shift (g : G ≃ G) (θ : T ≃⋆ₐ[ℂ] T) (σ : M ≃⋆ₐ[ℂ] M)
    (he : ∀ x, φ (θ x) = σ (φ x)) (e : I ≃ I)
    (hs : ∀ i a x y, (s (e i)).unit (g a) x y = θ ((s i).unit a x y)) :
    Translates (meanFamily s w φ hw) g σ := by
  intro A
  refine ⟨mapConfig g A,fun x y => ?_⟩
  rw [mean_family_units,mean_family_units,← Complex.coe_smul,← Complex.coe_smul,map_smul,map_sum]
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [shift_two_words (s i) (s (e i)) g θ (hs i),he]
end
end Entropy
