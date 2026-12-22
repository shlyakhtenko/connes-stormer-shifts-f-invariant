import Entropy.Tree.Growth
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.GCongr

/-! Word balls for the left Cayley graph of the free group on ι. -/
namespace Entropy
open Finset Filter Topology FreeGroup
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def shift (i : ι) : Equiv.Perm (FreeGroup ι) := Equiv.mulLeft (FreeGroup.of i)

def ball (ι : Type*) [DecidableEq ι] [Fintype ι] (n : ℕ) : Finset (FreeGroup ι) :=
  ((List.finite_length_le (ι × Bool) n).preimage
    (FreeGroup.toWord_injective (α := ι)).injOn).toFinset

@[simp] theorem mem_ball {x : FreeGroup ι} {n : ℕ} :
    x ∈ ball ι n ↔ FreeGroup.norm x ≤ n := by
  simp [ball, FreeGroup.norm]

@[simp] theorem ball_zero : ball ι 0 = {1} := by ext; simp

/-- A generator changes word length by one. Unequal parity rules out a tie. -/
theorem ball_inter (n : ℕ) (i : ι) :
    ball ι (n+1) ∩ (ball ι (n+1)).map (shift i).toEmbedding = expand shift i (ball ι n) := by
  ext x
  simp only [expand, mem_inter, mem_union, mem_map_equiv, mem_ball]
  let y := (shift i).symm x
  change (FreeGroup.norm x ≤ n+1 ∧ FreeGroup.norm y ≤ n+1) ↔
    FreeGroup.norm x ≤ n ∨ FreeGroup.norm y ≤ n
  have xy : of i * y = x := (shift i).apply_symm_apply x
  have hy : FreeGroup.norm y ≤ 1 + FreeGroup.norm x := by
    have h := norm_mul_le (of i)⁻¹ x
    rw [norm_inv_eq, norm_of] at h
    exact h
  have hx := norm_mul_le (of i) y
  rw [xy, norm_of] at hx
  have hred : Red ((of i).toWord ++ y.toWord) x.toWord := by
    conv_rhs => rw [← xy, toWord_mul]
    exact reduce.red
  obtain ⟨k, hk⟩ := hred.length
  rw [List.length_append, toWord_of, List.length_singleton] at hk
  unfold FreeGroup.norm at *
  omega

def fringe (A : Finset (FreeGroup ι)) (i : ι) : Finset (FreeGroup ι) :=
  (A.map (shift i).toEmbedding \ A) ∪ (A.map (shift i).symm.toEmbedding \ A)

theorem sphere_subset (n : ℕ) :
    ball ι (n+1) \ ball ι n ⊆ univ.biUnion (fringe (ball ι n)) := by
  intro x hx
  replace hx := Finset.mem_sdiff.mp hx
  simp only [mem_ball, FreeGroup.norm] at hx
  have hnot : x ∉ ball ι n := by simpa [FreeGroup.norm] using hx.2
  have he : mk x.toWord = x := mk_toWord
  cases hw : x.toWord with
  | nil => simp [hw] at hx
  | cons z l =>
    obtain ⟨i, b⟩ := z
    rw [hw] at he
    rw [hw, List.length_cons] at hx
    have hl : mk l ∈ ball ι n := mem_ball.mpr (norm_mk_le.trans (by omega))
    refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
    cases b
    · refine mem_union_right _ ?_
      refine mem_sdiff.mpr ⟨mem_map.mpr ⟨mk l, hl, ?_⟩, hnot⟩
      change (of i)⁻¹ * mk l = x
      rw [of, inv_mk, mul_mk]
      exact he
    · refine mem_union_left _ ?_
      refine mem_sdiff.mpr ⟨mem_map.mpr ⟨mk l, hl, ?_⟩, hnot⟩
      change of i * mk l = x
      rw [of, mul_mk]
      exact he

omit [Fintype ι] in
theorem fringe_le (A : Finset (FreeGroup ι)) (i : ι) :
    size (fringe A i) ≤ 2 * (size (expand shift i A) - size A) := by
  let p := shift i
  have h : (A.map p.symm.toEmbedding ∪ A).map p.toEmbedding = expand shift i A := by
    ext x
    simp [mem_map_equiv, expand, p]
  have h₁ := card_sdiff_add_card (A.map p.toEmbedding) A
  rw [union_comm] at h₁
  have h₂ := card_sdiff_add_card (A.map p.symm.toEmbedding) A
  rw [← card_map (s := A.map p.symm.toEmbedding ∪ A) p.toEmbedding, h] at h₂
  have hu := card_union_le (A.map p.toEmbedding \ A) (A.map p.symm.toEmbedding \ A)
  change (A.map p.toEmbedding \ A).card + A.card = (expand shift i A).card at h₁
  change (fringe A i).card ≤ _ at hu
  unfold size
  have hh : (fringe A i).card + 2 * A.card ≤ 2 * (expand shift i A).card := by omega
  linarith [(show ((fringe A i).card : ℝ) + 2 * A.card ≤ 2 * (expand shift i A).card from
    by exact_mod_cast hh)]

theorem ball_next_le (n : ℕ) :
    size (ball ι (n+1)) ≤ 2 * F shift size (ball ι n) +
      (2 * (Fintype.card ι : ℝ) - 1) * size (ball ι n) := by
  have h : (ball ι (n+1)).card ≤ (∑ i, (fringe (ball ι n) i).card) + (ball ι n).card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
      ((card_le_card (sphere_subset n)).trans card_biUnion_le) _)
  have hc : size (ball ι (n+1)) ≤ (∑ i, size (fringe (ball ι n) i)) + size (ball ι n) := by
    unfold size
    exact_mod_cast h
  have hs := sum_le_sum (s := univ) (fun i _ => fringe_le (ball ι n) i)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  unfold F
  linarith

theorem ball_F_size_le (n : ℕ) : F shift size (ball ι n) ≤ 1 := by
  induction n with
  | zero =>
    rw [ball_zero]
    have h : ∀ i : ι, size (expand shift i {1}) ≤ 2 := by
      intro i
      let A : Finset (FreeGroup ι) := {1}
      have hi := card_union_le A (A.map (shift i).toEmbedding)
      simp only [A, card_singleton, card_map] at hi
      unfold size expand
      exact_mod_cast hi
    have hs := sum_le_sum (s := univ) (fun i _ => h i)
    rw [sum_const, card_univ, nsmul_eq_mul] at hs
    unfold F
    rw [show size ({1} : Finset (FreeGroup ι)) = 1 by simp [size]]
    linarith
  | succ n ih =>
    have hsize : Submodular (size (α := FreeGroup ι)) := by
      intro U V
      unfold size
      exact_mod_cast (card_union_add_card_inter U V).le
    have h := F_pair_le shift hsize (fun i U => by simp [size]) (ball_inter n)
    linarith [ball_next_le (ι := ι) n]

theorem ball_size_bound (hr : 1 < Fintype.card ι) (n : ℕ) :
    size (ball ι n) + 1 ≤ 2 * (2 * (Fintype.card ι : ℝ) - 1) ^ n := by
  have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  induction n with
  | zero => simp [size]; norm_num
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ 2 * (Fintype.card ι : ℝ) - 1 by linarith)
    rw [pow_succ]
    linarith [ball_next_le (ι := ι) n, ball_F_size_le (ι := ι) n]

/-- Paths inside A, starting at 1 and traversing edges {y, s y} in either direction. -/
inductive Reached (A : Finset (FreeGroup ι)) : FreeGroup ι → Prop where
  | start (h : 1 ∈ A) : Reached A 1
  | step {x y} (i : ι) (hy : Reached A y) (hx : x ∈ A)
      (edge : x = of i * y ∨ y = of i * x) : Reached A x

def Rooted (A : Finset (FreeGroup ι)) : Prop := 1 ∈ A ∧ ∀ x ∈ A, Reached A x

theorem ball_rooted (n : ℕ) : Rooted (ball ι n) := by
  have h : (1 : FreeGroup ι) ∈ ball ι n := by simp
  refine ⟨h, fun x hx => ?_⟩
  have path (l : List (ι × Bool)) (hl : l.length ≤ n) : Reached (ball ι n) (mk l) := by
    induction l with
    | nil => exact .start h
    | cons z l ih =>
      have hx' : mk (z :: l) ∈ ball ι n := mem_ball.mpr (norm_mk_le.trans hl)
      obtain ⟨i, b⟩ := z
      refine .step i (ih (by simp at hl; omega)) hx' ?_
      cases b
      · right
        rw [← inv_mul_eq_iff_eq_mul]
        rw [of, inv_mk, mul_mk]
        rfl
      · left
        rw [of, mul_mk]
        rfl
  simpa only [mk_toWord] using path x.toWord (mem_ball.mp hx)

def f (a : Finset (FreeGroup ι) → ℝ) : EReal :=
  ⨅ A : {A : Finset (FreeGroup ι) // Rooted A}, (F shift a A.val : EReal)

theorem free_vanishing (hr : 1 < Fintype.card ι) {a : Finset (FreeGroup ι) → ℝ}
    (ha : Submodular a) (hzero : a ∅ = 0) (hn : ∀ U, 0 ≤ a U)
    (hinv : ∀ g U, a (U.map (Equiv.mulLeft g).toEmbedding) = a U)
    (hsmall : Tendsto (fun n => a (ball ι n) / size (ball ι n)) atTop (𝓝 0))
    (hf : 0 ≤ f a) : ∀ U, a U = 0 := by
  let κ := 2 * (Fintype.card ι : ℝ) - 1
  have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hp : 0 < κ := by unfold κ; linarith
  refine vanishing shift ha hzero hn (fun i => hinv (of i)) (e := 1)
    (fun x => by simpa using hinv x {1}) (ball ι) ball_zero ball_inter rfl hp ?_ ?_
  · have hlim : Tendsto (fun n => 2 * (a (ball ι n) / size (ball ι n))) atTop (𝓝 0) := by
      simpa using hsmall.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => div_nonneg (hn _) (pow_pos hp n).le) ?_
    intro n
    have hb : 0 < size (ball ι n) := by
      unfold size
      exact_mod_cast (card_pos.mpr ⟨1, (ball_rooted (ι := ι) n).1⟩)
    change a (ball ι n) / κ ^ n ≤ 2 * (a (ball ι n) / size (ball ι n))
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hp n) hb]
    have bound : size (ball ι n) ≤ 2 * κ ^ n := by
      unfold κ
      linarith [ball_size_bound hr n]
    linarith [mul_le_mul_of_nonneg_left bound (hn (ball ι n))]
  · apply le_iInf
    intro n
    exact hf.trans (iInf_le (fun A : {A : Finset (FreeGroup ι) // Rooted A} =>
      (F shift a A.val : EReal)) ⟨ball ι n, ball_rooted n⟩)

end
end Entropy
