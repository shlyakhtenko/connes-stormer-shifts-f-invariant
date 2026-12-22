import Entropy.Tree.Balls

/-! Geometry of finite rooted subtrees for Lemma 2.1. -/
namespace Entropy
open Finset FreeGroup Filter Topology
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A B : Finset (FreeGroup ι)}

theorem word_step (i : ι) (y : FreeGroup ι) :
    (of i * y).toWord = (i, true) :: y.toWord ∨
    y.toWord = (i, false) :: (of i * y).toWord := by
  rw [toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord]
  cases y.toWord with
  | nil => exact Or.inl rfl
  | cons z l =>
    obtain ⟨j,b⟩ := z
    by_cases h : i = j
    · subst j
      cases b <;> simp
    · simp [h]

theorem reached_suffix {x : FreeGroup ι} (h : Reached A x) (l : List (ι × Bool))
    (hl : l <:+ x.toWord) : mk l ∈ A := by
  induction h with
  | start h =>
    rw [toWord_one] at hl
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl.length_le)
    subst l
    exact h
  | @step x y i _ hx e ih =>
    have aux (z : ι × Bool) (h : x.toWord = z :: y.toWord) : mk l ∈ A := by
      rw [h, List.suffix_cons_iff] at hl
      rcases hl with he | hs
      · rw [he, ← h, mk_toWord]
        exact hx
      · exact ih hs
    have back (z : ι × Bool) (h : y.toWord = z :: x.toWord) : mk l ∈ A :=
      ih (hl.trans (by rw [h]; exact List.suffix_cons _ _))
    rcases e with rfl | rfl
    · exact (word_step i y).elim (aux _) (back _)
    · exact (word_step i x).elim (back _) (aux _)

def forward (i : ι) (x : FreeGroup ι) : Prop :=
  x.toWord = (i, true) :: ((shift i).symm x).toWord

def backward (i : ι) (x : FreeGroup ι) : Prop :=
  x.toWord = (i, false) :: (shift i x).toWord

open scoped Classical in
theorem edge_split (h : Rooted A) (i : ι) :
    size (A ∩ A.map (shift i).toEmbedding) =
      (∑ x ∈ A, if forward i x then (1 : ℝ) else 0) +
      ∑ x ∈ A, if backward i x then (1 : ℝ) else 0 := by
  classical
  let P := A.filter (forward i)
  let N := A.filter (backward i)
  have eq : A ∩ A.map (shift i).toEmbedding = P ∪ N.map (shift i).toEmbedding := by
    ext x
    simp only [P, N, mem_union, mem_map_equiv, mem_filter, mem_inter]
    constructor
    · rintro ⟨hx, hy⟩
      have hw := word_step i ((shift i).symm x)
      rw [show of i * (shift i).symm x = x from (shift i).apply_symm_apply x] at hw
      exact hw.elim (fun e => Or.inl ⟨hx,e⟩) (fun e =>
        Or.inr ⟨hy, by unfold backward; rw [Equiv.apply_symm_apply]; exact e⟩)
    · rintro (⟨hx,he⟩|⟨hy,he⟩)
      · refine ⟨hx, ?_⟩
        unfold forward at he
        simpa only [mk_toWord] using reached_suffix (h.2 x hx) ((shift i).symm x).toWord
          (by rw [he]; exact List.suffix_cons _ _)
      · refine ⟨?_, hy⟩
        unfold backward at he
        rw [Equiv.apply_symm_apply] at he
        simpa only [mk_toWord] using reached_suffix (h.2 _ hy) x.toWord
          (by rw [he]; exact List.suffix_cons _ _)
  have hd : Disjoint P (N.map (shift i).toEmbedding) := by
    intro s hs ht x hx
    have hp := (mem_filter.mp (hs hx)).2
    have hn := (mem_filter.mp (mem_map_equiv.mp (ht hx))).2
    unfold forward at hp
    unfold backward at hn
    rw [Equiv.apply_symm_apply] at hn
    have hp' := congrArg List.length hp
    have hn' := congrArg List.length hn
    simp only [List.length_cons] at hp' hn'
    omega
  rw [eq, size, card_union_of_disjoint hd, card_map]
  simp [P, N]

variable [Fintype ι]
open scoped Classical

theorem edge_weight (x : FreeGroup ι) :
    (∑ i : ι, ((if forward i x then (1 : ℝ) else 0) +
      (if backward i x then (1 : ℝ) else 0))) = 1 - (if x = 1 then 1 else 0) := by
  classical
  by_cases h : x = 1
  · subst x
    simp [forward, backward]
  rw [if_neg h, sub_zero]
  have he : mk x.toWord = x := mk_toWord
  cases hw : x.toWord with
  | nil => exact (h (toWord_eq_nil_iff.mp hw)).elim
  | cons z l =>
    obtain ⟨j,b⟩ := z
    rw [hw] at he
    rw [sum_eq_single j]
    · cases b
      · have hy : shift j x = mk l := by
          change of j * x = mk l
          rw [eq_comm, ← inv_mul_eq_iff_eq_mul, of, inv_mk, mul_mk]
          exact he
        have hred : (mk l).toWord = l := by
          have hh := word_step j x
          rw [show of j * x = mk l from hy, hw] at hh
          rcases hh with e | e
          · have hk := norm_mk_le (L₁ := l)
            rw [FreeGroup.norm, e, List.length_cons, List.length_cons] at hk
            omega
          · exact (List.cons.inj e).2.symm
        simp [forward, backward, hw, hy, hred]
      · have hy : (shift j).symm x = mk l := by
          apply (shift j).symm_apply_eq.mpr
          change x = of j * mk l
          rw [of, mul_mk]
          exact he.symm
        have hh := word_step j (mk l)
        rw [show of j * mk l = x by rw [of, mul_mk]; exact he, hw] at hh
        have hred : (mk l).toWord = l := by
          rcases hh with e | e
          · exact (List.cons.inj e).2.symm
          · have hk := norm_mk_le (L₁ := l)
            rw [FreeGroup.norm, e, List.length_cons, List.length_cons] at hk
            omega
        simp [forward, backward, hw, hy, hred]
    · intro i _ hij
      simp [forward, backward, hw, Ne.symm hij]
    · simp

theorem rooted_edges (h : Rooted A) :
    (∑ i, size (A ∩ A.map (shift i).toEmbedding)) = size A - 1 := by
  simp_rw [edge_split h, ← sum_add_distrib]
  rw [sum_comm]
  simp_rw [edge_weight]
  simp [sum_sub_distrib, h.1, size]

theorem rooted_size (h : Rooted A) : F shift size A = 1 :=
  F_size_eq_one shift (rooted_edges h)

omit [DecidableEq ι] [Fintype ι] in
theorem reached_mono {x : FreeGroup ι} (h : Reached A x) (hab : A ⊆ B) : Reached B x := by
  induction h with
  | start h => exact .start (hab h)
  | step i _ hx e ih => exact .step i ih (hab hx) e

omit [Fintype ι] in
theorem rooted_grow (ha : Rooted A) (hb : Rooted B) (hab : A ⊂ B) :
    ∃ x ∈ B, x ∉ A ∧ Rooted (insert x A) := by
  obtain ⟨x,hx,hout⟩ := exists_of_ssubset hab
  have path := hb.2 x hx
  clear hx
  induction path with
  | start _ => exact (hout ha.1).elim
  | @step x y i _ hx e ih =>
    by_cases hy : y ∈ A
    · refine ⟨x,hx,hout,mem_insert_of_mem ha.1,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact .step i (reached_mono (ha.2 _ hy) (subset_insert _ _)) (mem_insert_self ..) e
      · exact reached_mono (ha.2 _ hz) (subset_insert _ _)
    · exact ih hy

omit [Fintype ι] in
theorem rooted_chain (g : Finset (FreeGroup ι) → ℝ)
    (step : ∀ U x, Rooted U → x ∉ U → Rooted (insert x U) → g (insert x U) ≤ g U)
    {C : Finset (FreeGroup ι)} (hA : Rooted C) (hB : Rooted B) (hab : C ⊆ B) :
    g B ≤ g C := by
  by_cases he : C = B
  · exact le_of_eq (by rw [he])
  obtain ⟨x,hx,hn,hr⟩ := rooted_grow hA hB (Finset.ssubset_iff_subset_ne.mpr ⟨hab, he⟩)
  exact (rooted_chain g step hr hB (insert_subset hx hab)).trans (step C x hA hn hr)
termination_by B.card - C.card
decreasing_by
  rw [card_insert_of_notMem hn]
  have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab,he⟩)
  omega

theorem rooted_antitone {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U)
    (hA : Rooted A) (hB : Rooted B) (hab : A ⊆ B) : F shift a B ≤ F shift a A :=
  rooted_chain (F shift a) (fun _ _ h hn hr =>
    F_insert_le shift ha hi hn ((rooted_size hr).trans (rooted_size h).symm)) hA hB hab

theorem ball_cofinal (U : Finset (FreeGroup ι)) : ∃ n, U ⊆ ball ι n := by
  refine ⟨U.sup FreeGroup.norm, fun x hx => mem_ball.mpr ?_⟩
  exact Finset.le_sup (f := FreeGroup.norm) hx

theorem ball_mono : Monotone (ball ι) :=
  fun _ _ h _ hx => mem_ball.mpr ((mem_ball.mp hx).trans h)

theorem ball_antitone {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) :
    Antitone (fun n => F shift a (ball ι n)) :=
  fun _ _ h => rooted_antitone ha hi (ball_rooted _) (ball_rooted _) (ball_mono h)

theorem f_ball {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) :
    f a = infValue (fun n => F shift a (ball ι n)) := by
  unfold f infValue
  refine le_antisymm (le_iInf fun n => iInf_le_of_le ⟨ball ι n, ball_rooted n⟩ le_rfl) ?_
  refine le_iInf fun U => ?_
  obtain ⟨n,hn⟩ := ball_cofinal U.val
  exact iInf_le_of_le n (EReal.coe_le_coe_iff.mpr
    (rooted_antitone ha hi U.property (ball_rooted n) hn))

theorem ball_limit {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) :
    Tendsto (fun n => (F shift a (ball ι n) : EReal)) atTop (𝓝 (f a)) := by
  rw [f_ball ha hi]
  exact tendsto_infValue (ball_antitone ha hi)

theorem f_le_singleton {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) (hz : a ∅ = 0) :
    f a ≤ (a {1} : EReal) := by
  rw [f_ball ha hi]
  refine iInf_le_of_le 0 (EReal.coe_le_coe_iff.mpr ?_)
  change F shift a (ball ι 0) ≤ a {1}
  rw [ball_zero]
  let U : Finset (FreeGroup ι) := {1}
  have hs (i : ι) : a (expand shift i U) ≤ a U + a U := by
    have hd : Disjoint U (U.map (shift i).toEmbedding) := by
      simp [U, shift, FreeGroup.one_ne_of]
    have h := ha U (U.map (shift i).toEmbedding)
    rw [hi, disjoint_iff_inter_eq_empty.mp hd, hz, add_zero] at h
    exact h
  have h := sum_le_sum (s := univ) (fun i _ => hs i)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  change F shift a U ≤ a U
  unfold F
  linarith

end
end Entropy
