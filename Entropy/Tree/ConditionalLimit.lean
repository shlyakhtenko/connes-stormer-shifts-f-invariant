import Entropy.Tree.TwoCopies

namespace Entropy
open FreeGroup Finset Filter Topology
noncomputable section
variable {ι : Type*} [DecidableEq ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

def leftSet (g : G) (U : D) := U.map (Equiv.mulLeft g).toEmbedding

def simultaneous (g : G) := Equiv.sumCongr (Equiv.mulLeft g) (Equiv.mulLeft g)

def pairEval (L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ) (A B : D) := L (A.disjSum B)

structure PairLaw (K : D → D → ℝ) : Prop where
  sub : ∀ A B C E, K (A ∪ C) (B ∪ E) + K (A ∩ C) (B ∩ E) ≤ K A B + K C E
  inv : ∀ g A B, K (leftSet g A) (leftSet g B) = K A B

theorem pair_law {L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ} (hl : Submodular L)
    (hi : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U) : PairLaw (pairEval L) := by
  constructor
  · intro A B C E
    have hu : (A ∪ C).disjSum (B ∪ E) = A.disjSum B ∪ C.disjSum E := by
      ext x; cases x <;> simp
    have ht : (A ∩ C).disjSum (B ∩ E) = A.disjSum B ∩ C.disjSum E := by
      ext x; cases x <;> simp
    unfold pairEval
    rw [hu,ht]
    exact hl _ _
  · intro g A B
    have he : (leftSet g A).disjSum (leftSet g B) =
        (A.disjSum B).map (simultaneous g).toEmbedding := by
      ext x; cases x <;> simp [leftSet,simultaneous,mem_map_equiv]
    unfold pairEval
    rw [he,hi]

variable {K : Finset (FreeGroup ι) → Finset (FreeGroup ι) → ℝ} {d : Finset (FreeGroup ι) → ℝ}

theorem PairLaw.swap (h : PairLaw K) : PairLaw (fun A B => K B A) :=
  ⟨fun A B C E => h.sub B A E C, fun g A B => h.inv g B A⟩

theorem PairLaw.first (h : PairLaw K) :
    Submodular (fun A => K A ∅) ∧ ∀ g A, K (leftSet g A) ∅ = K A ∅ := by
  constructor
  · intro A B
    simpa using h.sub A ∅ B ∅
  · intro g A
    simpa [leftSet] using h.inv g A ∅

theorem PairLaw.diagonal (h : PairLaw K) :
    Submodular (fun A => K A A) ∧ ∀ g A, K (leftSet g A) (leftSet g A) = K A A :=
  ⟨fun A B => h.sub A A B B,fun g A => h.inv g A A⟩

def Conditional (K : D → D → ℝ) (d : D → ℝ) : Prop :=
  ∀ B, Tendsto (fun A => K A B - K A ∅) atTop (𝓝 (d B))

omit [DecidableEq ι] in
theorem leftSet_top (g : G) : Tendsto (leftSet g) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [eventually_ge_atTop (leftSet g⁻¹ A)] with B hB
  intro x hx
  rw [leftSet,mem_map_equiv]
  apply hB
  rw [leftSet,mem_map_equiv]
  simpa using hx

theorem conditional_law (h : PairLaw K) (hd : Conditional K d) :
    d ∅ = 0 ∧ Submodular d ∧ ∀ g B, d (leftSet g B) = d B := by
  refine ⟨tendsto_nhds_unique (hd ∅) (by simp),?_,?_⟩
  · intro B E
    apply le_of_tendsto_of_tendsto ((hd (B ∪ E)).add (hd (B ∩ E))) ((hd B).add (hd E))
    refine Eventually.of_forall fun A => ?_
    have he := h.sub A B A E
    simp only [union_idempotent,inter_self] at he
    dsimp
    linarith
  · intro g B
    apply tendsto_nhds_unique ((hd (leftSet g B)).comp (leftSet_top g))
    apply (hd B).congr'
    refine Eventually.of_forall fun A => ?_
    have he := h.inv g A ∅
    have hz : leftSet g ∅ = ∅ := by simp [leftSet]
    rw [hz] at he
    simp only [Function.comp_apply,h.inv,he]

variable [Fintype ι]

def pairF (K : D → D → ℝ) (m n : ℕ) :=
  (1 - 2 * (Fintype.card ι : ℝ)) * K (ball ι m) (ball ι n) +
    ∑ i, K (expand shift i (ball ι m)) (expand shift i (ball ι n))

theorem pairF_eq (L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ) (m n : ℕ) :
    pairF (pairEval L) m n = twoF L m n := by
  simp only [twoF,F,expand_both,pairF,pairEval]

theorem balls_top : Tendsto (ball ι) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  obtain ⟨n,hn⟩ := ball_cofinal A
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans (ball_mono hm)

theorem expanded_top (i : ι) :
    Tendsto (fun m => expand shift i (ball ι m)) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [balls_top.eventually (eventually_ge_atTop A)] with m hm
  exact Finset.Subset.trans hm subset_union_left

theorem conditional_difference (hd : Conditional K d) (n : ℕ) :
    Tendsto (fun m => pairF K m n - F shift (fun A => K A ∅) (ball ι m))
      atTop (𝓝 (F shift d (ball ι n))) := by
  unfold pairF F
  have h₁ := ((hd (ball ι n)).comp balls_top).const_mul (1 - 2 * (Fintype.card ι : ℝ))
  have h₂ := tendsto_finsetSum univ (fun i _ =>
    (hd (expand shift i (ball ι n))).comp (expanded_top i))
  apply (h₁.add h₂).congr'
  refine Eventually.of_forall fun m => ?_
  simp only [Function.comp_apply,sum_sub_distrib]
  ring

theorem pair_exchange (h : PairLaw K) (hd : Conditional K d)
    (h₁ : ∀ n, Antitone (fun m => pairF K m n)) (h₂ : ∀ m, Antitone (pairF K m)) :
    infValue (fun n => pairF K n n) = f (fun A => K A ∅) + f d := by
  obtain ⟨_,hs,hi⟩ := conditional_law h hd
  have hi' (i : ι) (A : D) : d (A.map (shift i).toEmbedding) = d A := hi (of i) A
  have hj (i : ι) (A : D) : K (A.map (shift i).toEmbedding) ∅ = K A ∅ :=
    h.first.2 (of i) A
  rw [f_ball h.first.1 hj,f_ball hs hi']
  exact exchange h₁ h₂ (ball_antitone h.first.1 hj) (ball_antitone hs hi')
    (conditional_difference hd)

/-- Proposition 2.2, with convergence over all finite conditioning sets. -/
theorem exchange_exhaustions {L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ}
    {c : Finset (FreeGroup ι) → ℝ} (hl : Submodular L)
    (hi : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U)
    (hc : Conditional (fun B A => pairEval L A B) c) (hd : Conditional (pairEval L) d) :
    (c ∅ = 0 ∧ Submodular c ∧ ∀ g A, c (leftSet g A) = c A) ∧
    (d ∅ = 0 ∧ Submodular d ∧ ∀ g B, d (leftSet g B) = d B) ∧
    (let v := f (fun A => pairEval L A A)
     v = ⨅ n, infValue (fun m => twoF L m n) ∧
     v = ⨅ m, infValue (twoF L m) ∧
     v = f (fun A => pairEval L A ∅) + f d ∧
     v = f (fun B => pairEval L ∅ B) + f c) := by
  have h := pair_law hl hi
  have hj (i : ι) (U) : L (U.map (both i).toEmbedding) = L U := hi (of i) U
  have h₁ (n : ℕ) : Antitone (fun m => twoF L m n) :=
    fun _ _ e => left_antitone hl hj _ (ball_rooted _) (ball_rooted _) (ball_mono e)
  have h₂ (m : ℕ) : Antitone (twoF L m) :=
    fun _ _ e => right_antitone hl hj _ (ball_rooted _) (ball_rooted _) (ball_mono e)
  refine ⟨conditional_law h.swap hc,conditional_law h hd,?_⟩
  dsimp only
  have he : f (fun A => pairEval L A A) = infValue (fun n => twoF L n n) := by
    rw [f_ball h.diagonal.1 (fun i => h.diagonal.2 (of i))]
    simp only [twoF,F,expand_both,pairEval]
  rw [he]
  have l : ∀ n, Antitone (fun m => pairF (pairEval L) m n) := by
    simpa only [pairF_eq] using h₁
  have r : ∀ m, Antitone (fun n => pairF (pairEval L) m n) := by
    intro m i j e
    simp only [pairF_eq]
    exact h₂ m e
  refine ⟨two_diag hl hj,diag_infValue (L := fun n m => twoF L m n) h₂ h₁,?_,?_⟩
  · simpa only [pairF_eq] using pair_exchange h hd l r
  · have he' := pair_exchange h.swap hc r l
    rw [← he']
    simp only [pairF,twoF,F,expand_both,pairEval]

end
end Entropy
