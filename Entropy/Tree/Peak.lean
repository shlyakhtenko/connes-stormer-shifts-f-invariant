import Entropy.Tree.Change
import Mathlib.Data.List.Lex

/-! Local geometry of Nielsen reduction. -/
namespace Entropy
open FreeGroup
noncomputable section
variable {ι : Type*} [DecidableEq ι]
abbrev Letters (ι : Type*) := List (ι × Bool)

omit [DecidableEq ι] in
theorem junction {i j : ι × Bool} {l r : Letters ι} (h : i ≠ j)
    (hl : IsReduced (invRev (i :: l))) (hr : IsReduced (j :: r)) :
    IsReduced (invRev (i :: l) ++ j :: r) := by
  apply List.IsChain.append hl hr
  rw [invRev_cons]
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  cases b <;> cases d <;> simp_all [invRev]

theorem split_words (l r : Letters ι) (hl : IsReduced l) (hr : IsReduced r) :
    ∃ a b t : Letters ι, l = a ++ invRev b ∧ r = a ++ t ∧
      ((mk l)⁻¹ * mk r).toWord = b ++ t := by
  have clean {l r : Letters ι} (hc : IsReduced (invRev l ++ r)) :
      ∃ a b t : Letters ι, l = a ++ invRev b ∧ r = a ++ t ∧
        ((mk l)⁻¹ * mk r).toWord = b ++ t := by
    refine ⟨[], invRev l, r, by simp, rfl, ?_⟩
    rw [inv_mk, mul_mk, toWord_mk, hc.reduce_eq]
  induction l generalizing r with
  | nil => exact clean (by simpa using hr)
  | cons i l ih =>
    have hi : IsReduced (invRev (i :: l)) := by
      rw [isReduced_iff_reduce_eq, reduce_invRev, hl.reduce_eq]
    cases r with
    | nil => exact clean (by simpa using hi)
    | cons j r =>
      by_cases e : i = j
      · subst j
        clear clean
        obtain ⟨a,b,t,h₁,h₂,h₃⟩ := ih r (List.IsChain.tail hl) (List.IsChain.tail hr)
        refine ⟨i :: a,b,t,by rw [h₁]; rfl,by rw [h₂]; rfl,?_⟩
        have e (z : Letters ι) : mk (i :: z) = mk [i] * mk z := by rw [mul_mk]; rfl
        rw [e l, e r, mul_inv_rev, mul_assoc, inv_mul_cancel_left, h₃]
      · exact clean (junction e hi hr)

variable [LinearOrder (ι × Bool)]

def earlier (x y : FreeGroup ι) : Prop :=
  norm x < norm y ∨ (norm x = norm y ∧ x.toWord < y.toWord)

theorem extend_lt {α : Type*} [LinearOrder α] {l r : List α}
    (h : l < r) (e : l.length = r.length) (s t : List α) : l ++ s < r ++ t := by
  change List.Lex (· < ·) l r at h
  induction h with
  | nil => simp at e
  | rel h => exact List.Lex.rel h
  | cons _ ih => exact List.Lex.cons (ih (by simpa using e))

theorem peak_split {p y : FreeGroup ι} (h : earlier (p⁻¹ * y) y) :
    ∃ a b : Letters ι, a <+: y.toWord ∧ p.toWord = a ++ invRev b ∧
      (b.length < a.length ∨ (b.length = a.length ∧ b < a)) := by
  obtain ⟨a,b,t,hp,hy,hx⟩ := split_words p.toWord y.toWord
    isReduced_toWord isReduced_toWord
  rw [mk_toWord, mk_toWord] at hx
  refine ⟨a,b,⟨t,hy.symm⟩,hp,?_⟩
  unfold earlier norm at h
  rw [hx,hy,List.length_append,List.length_append] at h
  rcases h with h | ⟨e,h⟩
  · exact .inl (by omega)
  refine .inr ⟨by omega, ?_⟩
  rcases lt_trichotomy b a with h' | h' | h'
  · exact h'
  · subst b; exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge (extend_lt h' (by omega) t t).le h).elim

theorem shorter_prefix {α : Type*} {a c y : List α}
    (ha : a <+: y) (hc : c <+: y) (e : a.length ≤ c.length) : a <+: c := by
  obtain ⟨t,rfl⟩ := hc
  rw [List.prefix_iff_eq_take, List.take_append_of_le_length e] at ha
  exact List.prefix_iff_eq_take.mpr ha

omit [LinearOrder (ι × Bool)] in
theorem opposite_peak {p : FreeGroup ι} {a b : Letters ι} (h : p.toWord = a ++ invRev b)
    (le : b.length ≤ a.length) (hp : a <+: (p⁻¹).toWord) : p = p⁻¹ := by
  have he : (p⁻¹).toWord = b ++ invRev a := by
    rw [toWord_inv,h,invRev_append,invRev_invRev]
  have hb : b <+: (p⁻¹).toWord := ⟨_, he.symm⟩
  obtain ⟨c,hc⟩ := shorter_prefix hb hp le
  subst a
  rw [he, invRev_append] at hp
  obtain ⟨d,hd⟩ := hp
  rw [List.append_assoc] at hd
  have eq := List.append_inj_left (List.append_cancel_left hd) (by simp [invRev_length])
  apply toWord_injective
  rw [h, he, invRev_append, List.append_assoc, ← eq]

variable [Fintype ι]

def belowWord (l : Letters ι) : Finset (Letters ι) := by
  classical
  exact (List.finite_length_le (ι × Bool) l.length).toFinset.filter
    (fun t => t.length = l.length ∧ t < l)

theorem mem_belowWord (l t : Letters ι) :
    t ∈ belowWord l ↔ t.length = l.length ∧ t < l := by
  simp [belowWord]
  grind

def halfRank (l : Letters ι) := (belowWord (l.take (l.length / 2))).card

def tie (p : FreeGroup ι) := halfRank p.toWord + halfRank (p⁻¹).toWord

theorem tie_inv (p : FreeGroup ι) : tie p⁻¹ = tie p := by
  simp [tie, add_comm]

theorem rank_lt {a b t : Letters ι} (h : b < a) (e : b.length = a.length)
    (ht : a.length ≤ t.length) : halfRank (b ++ t) < halfRank (a ++ t) := by
  let n := (a.length + t.length) / 2
  have he : (b ++ t).take n < (a ++ t).take n := by
    rw [List.take_append,List.take_append,e,List.take_of_length_le (show b.length ≤ n by
      unfold n; omega),List.take_of_length_le (show a.length ≤ n by unfold n; omega)]
    exact extend_lt h e _ _
  have hl : ((b ++ t).take n).length = ((a ++ t).take n).length := by simp [e]
  unfold halfRank
  rw [List.length_append,List.length_append,e]
  apply Finset.card_lt_card
  constructor
  · intro x hx
    rw [mem_belowWord] at hx ⊢
    exact ⟨hx.1.trans hl,lt_trans hx.2 he⟩
  · intro hx
    have := hx ((mem_belowWord _ _).mpr ⟨hl,he⟩)
    exact lt_irrefl _ ((mem_belowWord _ _).mp this).2

theorem tie_lt {p q : FreeGroup ι} {a b t : Letters ι} (h : b < a)
    (e : b.length = a.length) (ht : a.length ≤ t.length)
    (hp : p.toWord = b ++ t) (hq : q.toWord = a ++ t) : tie p < tie q := by
  have he : halfRank (p⁻¹).toWord = halfRank (q⁻¹).toWord := by
    rw [toWord_inv,toWord_inv,hp,hq,invRev_append,invRev_append]
    unfold halfRank
    simp only [List.length_append,invRev_length,e]
    have le : (t.length + a.length) / 2 ≤ (invRev t).length := by
      rw [invRev_length]; omega
    rw [List.take_append_of_le_length le,List.take_append_of_le_length le]
  unfold tie
  rw [he,hp,hq]
  exact Nat.add_lt_add_right (rank_lt h e ht) _

def preferred (p q : FreeGroup ι) : Prop :=
  norm p < norm q ∨ norm p = norm q ∧ tie p < tie q

theorem improve {p q : FreeGroup ι} {a b : Letters ι} (hp : p.toWord = a ++ invRev b)
    (h : b.length < a.length ∨ b.length = a.length ∧ b < a) (hq : a <+: q.toWord) :
    preferred (p⁻¹ * q) q ∨ preferred (p⁻¹ * q) p := by
  obtain ⟨t,ht⟩ := hq
  have he : p⁻¹ * q = mk (b ++ t) := by
    have ep : p = mk a * (mk b)⁻¹ := by rw [inv_mk,mul_mk,← hp,mk_toWord]
    have eq : q = mk a * mk t := by rw [mul_mk,ht,mk_toWord]
    rw [ep,eq,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_mk]
  have hl : norm (p⁻¹ * q) ≤ b.length + t.length := by
    rw [he,← List.length_append]; exact norm_mk_le
  have hq' : norm q = a.length + t.length := by unfold norm; rw [← ht,List.length_append]
  have hp' : norm p = a.length + b.length := by
    unfold norm; rw [hp,List.length_append,invRev_length]
  by_cases h₁ : norm (p⁻¹ * q) < norm q
  · exact .inl (.inl h₁)
  by_cases h₂ : norm (p⁻¹ * q) < norm p
  · exact .inr (.inl h₂)
  rcases h with h | ⟨e,h⟩
  · omega
  refine .inl (.inr ⟨by omega, tie_lt h e (by omega : a.length ≤ t.length) ?_ ht.symm⟩)
  have sub : List.Sublist (p⁻¹ * q).toWord (b ++ t) := by rw [he,toWord_mk]; exact reduce.red.sublist
  apply sub.eq_of_length
  rw [List.length_append,← FreeGroup.norm]
  omega

theorem peak_unique {p q y : FreeGroup ι}
    (hp : earlier (p⁻¹ * y) y) (hq : earlier (q⁻¹ * y) y)
    (h : ∀ u v, (u = p ∧ v = q) ∨ (u = q ∧ v = p) → u ≠ v → u ≠ v⁻¹ →
      ¬preferred (u⁻¹ * v) v ∧ ¬preferred (u⁻¹ * v) u) : p = q := by
  by_cases ne : p = q
  · exact ne
  obtain ⟨a,b,ha,ep,hb⟩ := peak_split hp
  obtain ⟨c,d,hc,eq,hd⟩ := peak_split hq
  rcases le_total a.length c.length with e | e
  · have hq' := (shorter_prefix ha hc e).trans (show c <+: q.toWord from ⟨_,eq.symm⟩)
    by_cases he : p = q⁻¹
    · rw [← (show p⁻¹ = q from inv_eq_iff_eq_inv.mpr he)] at hq' ⊢
      exact opposite_peak ep (by omega) hq'
    have hn := h p q (.inl ⟨rfl,rfl⟩) ne he
    exact (improve ep hb hq').elim (fun k => (hn.1 k).elim) (fun k => (hn.2 k).elim)
  · have hp' := (shorter_prefix hc ha e).trans (show a <+: p.toWord from ⟨_,ep.symm⟩)
    by_cases he : q = p⁻¹
    · have he' : q⁻¹ = p := inv_eq_iff_eq_inv.mpr he
      rw [← he'] at hp' ⊢
      exact (opposite_peak eq (by omega) hp').symm
    have hn := h q p (.inr ⟨rfl,rfl⟩) (Ne.symm ne) he
    exact (improve eq hd hp').elim (fun k => (hn.1 k).elim) (fun k => (hn.2 k).elim)

end
end Entropy
