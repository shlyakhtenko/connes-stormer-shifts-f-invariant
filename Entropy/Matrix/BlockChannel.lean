import Entropy.Matrix.TensorWord

namespace Entropy
open Matrix Finset
noncomputable section
variable {G F : Type} [Group G] [DecidableEq G] {T : AlgebraData} (S : TensorSystem G T)

theorem site_block_range (A : Finset G) (g : G) (x : S.base) :
    ∃ y : S.block A, S.incl A y = if g ∈ A then S.site g x else 0 := by
  by_cases hg : g ∈ A
  · rw [if_pos hg]
    change S.site g x ∈ (S.incl A).range
    rw [S.generated]
    apply StarAlgebra.mem_adjoin_of_mem
    exact Set.mem_iUnion₂.mpr ⟨g,hg,x,rfl⟩
  · exact ⟨0,by rw [if_neg hg,map_zero]⟩

def localSite (A : Finset G) (g : G) (x : S.base) : S.block A :=
  Classical.choose (site_block_range S A g x)

theorem local_site_apply (A : Finset G) (g : G) (x : S.base) :
    S.incl A (localSite S A g x) = if g ∈ A then S.site g x else 0 :=
  Classical.choose_spec (site_block_range S A g x)

theorem local_site_commute (A : Finset G) (g h : G) (hne : g ≠ h) (x y : S.base) :
    Commute (localSite S A g x) (localSite S A h y) := by
  apply S.embeds A
  rw [map_mul,map_mul,local_site_apply,local_site_apply]
  split_ifs <;> simp [ (S.commute g h hne x y).eq ]

variable [Fintype F] [DecidableEq F] (u : Channel (fullMatrix F) S.base.toAlgebraData)

def blockUnits (A : Finset G) : SiteUnits G F (S.block A).toAlgebraData where
  unit g i j := localSite S A g (u (single i j 1))
  comm g h hne _ _ _ _ := local_site_commute S A g h hne _ _

theorem block_word_image (A : Finset G) (i j : Config A F) :
    S.incl A (tensorWord (blockUnits S u A) i j) =
      tensorWord (localUnits S.site S.commute u) i j := by
  unfold tensorWord
  rw [Finset.map_noncommProd]
  apply noncommProd_congr rfl
  intro g hg
  simp only [wordEntry,dif_pos hg,blockUnits,localUnits,local_site_apply,if_pos hg]

variable [Nonempty F]

theorem block_channel (A : Finset G) :
    ∃ w : Channel (fullMatrix (Config A F)) (S.block A).toAlgebraData, ∀ i j,
      S.incl A (w (single i j 1)) = tensorWord (localUnits S.site S.commute u) i j := by
  obtain ⟨b,hb⟩ := unit_gram u
  have he (g : G) (i j : F) : (blockUnits S u A).unit g i j =
      ∑ t, star (localSite S A g (b t i)) * localSite S A g (b t j) := by
    apply S.embeds A
    simp only [blockUnits,map_sum,map_mul,map_star,local_site_apply,hb]
    by_cases h : g ∈ A
    · simp [h]
    · simp [h]
  obtain ⟨L,fl,a,ha⟩ := word_gram (blockUnits S u A)
    (fun g t i => localSite S A g (b t i)) he
    (fun g h hne _ _ _ _ => local_site_commute S A g h hne _ _) A
  have hu : ∑ i : Config A F, tensorWord (blockUnits S u A) i i = 1 := by
    apply S.embeds A
    rw [map_sum,map_one]
    simp_rw [block_word_image]
    apply word_normalized
    intro g
    change ∑ i, S.site g (u (single i i 1)) = 1
    rw [← map_sum,← map_sum,Matrix.sum_single_one,u.unital,map_one]
  refine ⟨gramChannel _ a ha hu,fun i j => ?_⟩
  change S.incl A (fromUnits (fun k l => tensorWord (blockUnits S u A) k l) (single i j 1)) = _
  rw [fromUnits_single,block_word_image]

end
end Entropy
