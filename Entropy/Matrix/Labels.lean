import Entropy.Matrix.Pinching

namespace Entropy
open Matrix Finset
noncomputable section
variable {G F α : Type} [DecidableEq G] {T : AlgebraData} (s : SiteUnits G F T)
  (r : F → α) {U : Finset G}

def labels (x : Config U F) : Config U α := r ∘ x

theorem word_off (hz : ∀ g i j, r i ≠ r j → s.unit g i j = 0)
    (x y : Config U F) (h : labels r x ≠ labels r y) : tensorWord s x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  unfold tensorWord
  rw [← Finset.mul_noncommProd_erase U i.property]
  simp only [wordEntry,dif_pos i.property,hz _ _ _ hi,zero_mul]

variable [DecidableEq F] [DecidableEq α]

theorem word_masked (hz : ∀ g i j, r i ≠ r j → s.unit g i j = 0)
    (hm : ∀ g i j k l, s.unit g i j * s.unit g k l =
      if j = k ∧ r i = r j then s.unit g i l else 0)
    (x y z w : Config U F) :
    tensorWord s x y * tensorWord s z w =
      if y = z ∧ labels r x = labels r y then tensorWord s x w else 0 := by
  by_cases hxy : labels r x = labels r y
  · have hl (i : U) : r (x i) = r (y i) := congrFun hxy i
    simp only [hxy,and_true]
    have hc : Set.Pairwise (↑U : Set G) (fun i j =>
        Commute (wordEntry s z w i) (wordEntry s x y j)) := by
      intro i hi j hj hne
      simp only [wordEntry,dif_pos (show i ∈ U from hi),dif_pos (show j ∈ U from hj)]
      exact s.comm i j hne _ _ _ _
    unfold tensorWord
    rw [← Finset.noncommProd_mul_distrib _ _ _ _ hc]
    split
    next h =>
      subst z
      apply Finset.noncommProd_congr rfl
      intro i hi
      simp only [Pi.mul_apply,wordEntry,dif_pos hi,hm,hl,if_true,and_self]
    next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [← Finset.mul_noncommProd_erase U i.property]
      simp only [Pi.mul_apply,wordEntry,dif_pos i.property,hm,hl,and_true,if_neg hi,zero_mul]
  · rw [word_off s r hz _ _ hxy,zero_mul,if_neg (fun h => hxy h.2)]

def pairConfig (U : Finset G) :
    PairsOf (labels (U := U) r) ≃ Config U (PairsOf r) where
  toFun p i := ⟨(p.val.1 i,p.val.2 i),congrFun p.property i⟩
  invFun x := ⟨(fun i => (x i).val.1,fun i => (x i).val.2),funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq F] in
theorem pair_count [Fintype F] (A : Finset G) :
    Fintype.card (PairsOf (labels (U := A) r)) = Fintype.card (PairsOf r) ^ A.card := by
  rw [Fintype.card_congr (pairConfig r A)]
  simp [Config]

variable [Group G] [Fintype F] (S : TensorSystem G T)
  (u : Channel (fullMatrix F) S.base.toAlgebraData)

theorem block_word_law (h : HasBlocks r u)
    (v : Channel (fullMatrix (Config U F)) (S.block U).toAlgebraData)
    (hv : ∀ i j, S.incl U (v (single i j 1)) =
      tensorWord (localUnits S.site S.commute u) i j) :
    HasBlocks (labels (U := U) r) v := by
  let m := localUnits S.site S.commute u
  have hz (g : G) (i j : F) (he : r i ≠ r j) : m.unit g i j = 0 := by
    change S.site g (u (single i j 1)) = 0
    rw [h.1 i j he,map_zero]
  have hm (g : G) (i j k l : F) : m.unit g i j * m.unit g k l =
      if j = k ∧ r i = r j then m.unit g i l else 0 := by
    change S.site g (u (single i j 1)) * S.site g (u (single k l 1)) =
      if j = k ∧ r i = r j then S.site g (u (single i l 1)) else 0
    rw [← map_mul,h.2]
    split <;> simp
  constructor
  · intro x y he
    apply S.embeds U
    rw [hv,map_zero]
    exact word_off m r hz x y he
  · intro x y z w
    apply S.embeds U
    rw [map_mul,hv,hv,word_masked m r hz hm]
    split <;> simp only [hv,map_zero,m]

end
end Entropy
