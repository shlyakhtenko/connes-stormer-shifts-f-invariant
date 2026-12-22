import Entropy.Tree.Connected

namespace Entropy
open Finset FreeGroup
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
local notation "G" => FreeGroup ι

def ray (n : ℕ) (i : ι) (s : Bool) :=
  ((ball ι n).map (if s then shift i else (shift i).symm).toEmbedding) \ ball ι n

theorem ray_head {n : ℕ} {i : ι} {s : Bool} {x : G} (h : x ∈ ray n i s) :
    x ∈ ball ι (n+1) ∧ ∃ l, x.toWord = (i,s) :: l := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp h
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hm
  rw [mem_ball,FreeGroup.norm] at hy
  cases s
  · change (of i)⁻¹ * y ∉ ball ι n at hn
    change (of i)⁻¹ * y ∈ ball ι (n+1) ∧ ∃ l, ((of i)⁻¹ * y).toWord = (i,false) :: l
    rw [mem_ball,FreeGroup.norm] at hn ⊢
    have he := word_step i ((of i)⁻¹ * y)
    rw [mul_inv_cancel_left] at he
    rcases he with he | he
    · rw [he,List.length_cons] at hy
      omega
    · exact ⟨by rw [he,List.length_cons]; omega,_,he⟩
  · change of i * y ∉ ball ι n at hn
    change of i * y ∈ ball ι (n+1) ∧ ∃ l, (of i * y).toWord = (i,true) :: l
    rw [mem_ball,FreeGroup.norm] at hn ⊢
    rcases word_step i y with he | he
    · exact ⟨by rw [he,List.length_cons]; omega,_,he⟩
    · rw [he,List.length_cons] at hy
      omega

theorem fringe_head {n : ℕ} {i : ι} {x : G} (h : x ∈ fringe (ball ι n) i) :
    x ∈ ball ι (n+1) ∧ ∃ s l, x.toWord = (i,s) :: l := by
  rcases mem_union.mp h with h | h
  · obtain ⟨hm,l,hl⟩ := ray_head (n := n) (i := i) (s := true) h
    exact ⟨hm,_,l,hl⟩
  · obtain ⟨hm,l,hl⟩ := ray_head (n := n) (i := i) (s := false) h
    exact ⟨hm,_,l,hl⟩

theorem sphere_partition (n : ℕ) :
    ball ι n ∪ univ.biUnion (fringe (ball ι n)) = ball ι (n+1) := by
  apply Subset.antisymm
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact ball_mono (Nat.le_succ n) h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (fringe_head hi).1
  · intro x hx
    by_cases h : x ∈ ball ι n
    · exact mem_union_left _ h
    exact mem_union_right _ (sphere_subset n (mem_sdiff.mpr ⟨hx,h⟩))

variable {a : Finset (FreeGroup ι) → ℝ}

theorem fringe_increment (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) (n : ℕ) (i : ι) :
    a (ball ι n ∪ fringe (ball ι n) i) - a (ball ι n) ≤
      2 * (a (expand shift i (ball ι n)) - a (ball ι n)) := by
  let A := ball ι n
  let P := ray n i true
  let Q := ray n i false
  have hd : Disjoint Q (A ∪ P) := by
    refine disjoint_left.mpr fun x hx h => ?_
    rcases mem_union.mp h with h | h
    · exact (mem_sdiff.mp hx).2 h
    obtain ⟨_,l,hl⟩ := ray_head hx
    obtain ⟨_,t,ht⟩ := ray_head h
    rw [hl] at ht
    simp at ht
  have h₁ : A ∪ P = expand shift i A := by
    ext x; simp [P,ray,expand,A]
  have h₂ : (A ∪ Q).map (shift i).toEmbedding = expand shift i A := by
    ext x; simp [Q,ray,expand,A,mem_map_equiv]; tauto
  have h := ha.block (show A ⊆ A ∪ P from subset_union_left) hd
  have he := hi i (A ∪ Q)
  rw [h₂] at he
  change a (A ∪ (P ∪ Q)) - a A ≤ 2 * (a (expand shift i A) - a A)
  rw [← union_assoc]
  linarith [congrArg a h₁]

theorem sphere_increment (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) (n : ℕ) (s : Finset ι) :
    a (ball ι n ∪ s.biUnion (fringe (ball ι n))) - a (ball ι n) ≤
      ∑ i ∈ s, 2 * (a (expand shift i (ball ι n)) - a (ball ι n)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi' ih =>
    let A := ball ι n
    have hd : Disjoint (fringe A i) (A ∪ s.biUnion (fringe A)) := by
      refine disjoint_left.mpr fun x hx h => ?_
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp hx with k | k <;> exact (mem_sdiff.mp k).2 h
      obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp h
      obtain ⟨_,_,_,he⟩ := fringe_head hx
      obtain ⟨_,_,_,he'⟩ := fringe_head hx'
      rw [he] at he'
      have e : i = j := congrArg Prod.fst (List.cons.inj he').1
      exact hi' (e.symm ▸ hj)
    have h := ha.block (show A ⊆ A ∪ s.biUnion (fringe A) from subset_union_left) hd
    rw [biUnion_insert,union_comm (fringe _ i),← union_assoc,sum_insert hi']
    dsimp [A] at h
    linarith [fringe_increment ha hi n i]

theorem ball_squeeze (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) (n : ℕ) :
    let δ := (a (ball ι (n+1)) - (2 * (Fintype.card ι : ℝ) - 1) * a (ball ι n)) / 2
    F shift a (ball ι (n+1)) ≤ δ ∧ δ ≤ F shift a (ball ι n) := by
  have h := sphere_increment ha hi n univ
  rw [sphere_partition,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  have hl := F_pair_le shift ha hi (ball_inter n)
  have hm : F shift a (ball ι (n+1)) ≤ F shift a (ball ι n) :=
    ball_antitone ha hi (Nat.le_succ n)
  dsimp only
  constructor
  · linarith
  · unfold F
    linarith

end
end Entropy
