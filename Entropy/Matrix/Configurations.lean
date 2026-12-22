import Entropy.Matrix.ChannelFamily

namespace Entropy
open Finset Matrix
noncomputable section
variable {G F : Type} [DecidableEq G] {A B C : Finset G}

abbrev Config (A : Finset G) (F : Type) := ↥A → F

def mergeConfig (h : Disjoint A B) (e : A ∪ B = C) : Config A F × Config B F ≃ Config C F where
  toFun w i := if hi : i.val ∈ A then w.1 ⟨i.val,hi⟩ else
    w.2 ⟨i.val, (mem_union.mp (e.symm ▸ i.property : i.val ∈ A ∪ B)).resolve_left hi⟩
  invFun x := (fun i => x ⟨i.val,by rw [← e]; exact mem_union_left _ i.property⟩,
    fun i => x ⟨i.val,by rw [← e]; exact mem_union_right _ i.property⟩)
  left_inv w := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      have hi : i.val ∉ A := fun hi => disjoint_left.mp h hi i.property
      simp [hi]
  right_inv x := by
    funext i
    dsimp
    split <;> rfl

theorem merge_left (h : Disjoint A B) (e : A ∪ B = C)
    (x : Config A F) (y : Config B F) (i : C) (hi : i.val ∈ A) :
    mergeConfig h e (x,y) i = x ⟨i.val,hi⟩ := by simp [mergeConfig,hi]

theorem merge_right (h : Disjoint A B) (e : A ∪ B = C)
    (x : Config A F) (y : Config B F) (i : C) (hi : i.val ∈ B) :
    mergeConfig h e (x,y) i = y ⟨i.val,hi⟩ := by
  have hn : i.val ∉ A := fun ha => disjoint_left.mp h ha hi
  simp [mergeConfig,hn]

theorem merge_assoc {U V W : Finset G}
    (hab : Disjoint A B) (hbc : Disjoint B C) (huc : Disjoint U C) (hav : Disjoint A V)
    (eab : A ∪ B = U) (ebc : B ∪ C = V) (euc : U ∪ C = W) (eav : A ∪ V = W)
    (a : Config A F) (b : Config B F) (c : Config C F) :
    mergeConfig huc euc (mergeConfig hab eab (a,b),c) =
      mergeConfig hav eav (a,mergeConfig hbc ebc (b,c)) := by
  funext i
  have hi : i.val ∈ (A ∪ B) ∪ C := by rw [eab,euc]; exact i.property
  rw [mem_union,mem_union] at hi
  rcases hi with (ha | hb) | hc
  · have hu : i.val ∈ U := by rw [← eab]; exact mem_union_left _ ha
    rw [merge_left _ _ _ _ _ hu,merge_left hab eab a b ⟨i.val,hu⟩ ha,merge_left _ _ _ _ _ ha]
  · have hu : i.val ∈ U := by rw [← eab]; exact mem_union_right _ hb
    have hv : i.val ∈ V := by rw [← ebc]; exact mem_union_left _ hb
    rw [merge_left _ _ _ _ _ hu,merge_right hab eab a b ⟨i.val,hu⟩ hb,merge_right _ _ _ _ _ hv,
      merge_left hbc ebc b c ⟨i.val,hv⟩ hb]
  · have hv : i.val ∈ V := by rw [← ebc]; exact mem_union_right _ hc
    rw [merge_right _ _ _ _ _ hc,merge_right _ _ _ _ _ hv,merge_right hbc ebc b c ⟨i.val,hv⟩ hc]

variable {T M : AlgebraData}

structure SiteUnits (G F : Type) (T : AlgebraData) where
  unit : G → F → F → T
  comm : ∀ g h, g ≠ h → ∀ i j k l, Commute (unit g i j) (unit h k l)

variable (s : SiteUnits G F T)

def wordEntry (x y : Config A F) (g : G) :=
  if h : g ∈ A then s.unit g (x ⟨g,h⟩) (y ⟨g,h⟩) else 1

def tensorWord (x y : Config A F) : T :=
  A.noncommProd (wordEntry s x y) (by
    intro g hg k hk h
    change Commute (wordEntry s x y g) (wordEntry s x y k)
    rw [wordEntry,wordEntry,dif_pos (show g ∈ A from hg),dif_pos (show k ∈ A from hk)]
    exact s.comm g k h _ _ _ _)

theorem word_split (h : Disjoint A B) (e : A ∪ B = C)
    (x y : Config A F) (z w : Config B F) :
    tensorWord s (mergeConfig h e (x,z)) (mergeConfig h e (y,w)) =
      tensorWord s x y * tensorWord s z w := by
  subst C
  unfold tensorWord
  rw [noncommProd_union_of_disjoint h]
  congr 1
  · apply noncommProd_congr rfl
    intro g hg
    have ht : g ∈ A ∪ B := mem_union_left _ hg
    simp only [wordEntry,dif_pos ht,dif_pos hg]
    rw [merge_left h rfl x z ⟨g,ht⟩ hg,merge_left h rfl y w ⟨g,ht⟩ hg]
  · apply noncommProd_congr rfl
    intro g hg
    have ht : g ∈ A ∪ B := mem_union_right _ hg
    simp only [wordEntry,dif_pos ht,dif_pos hg]
    rw [merge_right h rfl x z ⟨g,ht⟩ hg,merge_right h rfl y w ⟨g,ht⟩ hg]

variable [Fintype F] [DecidableEq F]
  (inc : ∀ A : Finset G, Channel (fullMatrix (Config A F)) T)
  (hw : ∀ A i j, inc A (single i j 1) = tensorWord s i j)

include hw in
theorem word_identity (U : Finset G) : ∑ i : Config U F, tensorWord s i i = 1 := by
  simp_rw [← hw]
  rw [← map_sum,Matrix.sum_single_one,(inc U).unital]

def tensorFamily (hw : ∀ A i j, inc A (single i j 1) = tensorWord s i j)
    (φ : Channel T M) : ChannelFamily M (fun A : Finset G => Config A F) where
  ch U := φ.comp (inc U)
  split := mergeConfig
  assoc := merge_assoc
  left := by
    intro U V W h e i j
    change (∑ k : Config V F, φ (inc W (single (mergeConfig h e (i,k))
      (mergeConfig h e (j,k)) 1))) = φ (inc U (single i j 1))
    simp only [hw,word_split]
    rw [← map_sum,← Finset.mul_sum,word_identity s inc hw,mul_one]
  right := by
    intro U V W h e i j
    change (∑ k : Config U F, φ (inc W (single (mergeConfig h e (k,i))
      (mergeConfig h e (k,j)) 1))) = φ (inc V (single i j 1))
    simp only [hw,word_split]
    rw [← map_sum,← Finset.sum_mul,word_identity s inc hw,one_mul]

end
end Entropy
