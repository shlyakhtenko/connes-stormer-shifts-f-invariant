import Entropy.Matrix.EigenRate
import Entropy.Tree.ConditionalLimit

namespace Entropy
open Filter Topology FreeGroup Finset
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def excess (a : Finset (FreeGroup ι) → ℝ) (t : ℝ) (A : Finset (FreeGroup ι)) :=
  a A + size A * t

structure ExchangeSide (L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ)
    (c d : Finset (FreeGroup ι) → ℝ) (s t : ℝ) : Prop where
  sub : Submodular L
  inv : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U
  first : Conditional (fun B A => pairEval L A B) c
  second : Conditional (pairEval L) d
  empty : pairEval L ∅ ∅ = 0
  single : pairEval L {1} ∅ ≤ s
  lower : ∀ A, 0 ≤ excess d t A

variable {L P : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ}
  {c d a b : Finset (FreeGroup ι) → ℝ} {s t : ℝ}

theorem exchange_upper (h : ExchangeSide L c d s t)
    (U : Finset (FreeGroup ι)) (hu : Rooted U) :
    f (fun A => pairEval L A A) ≤ ((s + F shift d U : ℝ) : EReal) := by
  have hs := (pair_law h.sub h.inv).first
  have hm := f_le_singleton hs.1 (fun i => hs.2 (of i)) h.empty
  obtain ⟨_,_,he⟩ := exchange_exhaustions h.sub h.inv h.first h.second
  rw [he.2.2.1,EReal.coe_add]
  exact add_le_add (hm.trans (EReal.coe_le_coe_iff.mpr h.single)) (iInf_le (fun W : {A : Finset (FreeGroup ι) // Rooted A} => (F shift d W.val : EReal)) ⟨U,hu⟩)

omit [Fintype ι] in
theorem excess_law (h : ExchangeSide L c d s t) :
    excess d t ∅ = 0 ∧ Submodular (excess d t) ∧ ∀ g A, excess d t (leftSet g A) = excess d t A := by
  obtain ⟨hz,hs,hi⟩ := conditional_law (pair_law h.sub h.inv) h.second
  refine ⟨by simp [excess,hz,size],?_,?_⟩
  · intro A B
    have he : size (A ∪ B) + size (A ∩ B) = size A + size B := by
      unfold size
      exact_mod_cast card_union_add_card_inter A B
    unfold excess
    linarith [hs A B,congrArg (· * t) he]
  · intro g A
    unfold excess
    rw [hi]
    simp [size,leftSet]

theorem exchange_cancel (h : ExchangeSide L c d s t) (k : ExchangeSide P a b t s)
    (hpos : 0 ≤ f (fun A => pairEval L A A) + f (fun A => pairEval P A A)) :
    0 ≤ f (fun A => excess d t A + excess b s A) := by
  apply le_iInf
  rintro ⟨U,hu⟩
  have hp := hpos.trans (add_le_add (exchange_upper h U hu) (exchange_upper k U hu))
  rw [← EReal.coe_add] at hp
  have he : F shift (fun A => excess d t A + excess b s A) U =
      s + F shift d U + (t + F shift b U) := by
    have ht := F_size_mul shift U (rooted_size hu) t
    have hs := F_size_mul shift U (rooted_size hu) s
    simp only [F,excess,sum_add_distrib] at ht hs ⊢
    linarith
  change 0 ≤ (F shift _ U : EReal)
  rw [he]
  exact hp

theorem exchange_vanishing (hr : 1 < Fintype.card ι)
    (h : ExchangeSide L c d s t) (k : ExchangeSide P a b t s)
    (hpos : 0 ≤ f (fun A => pairEval L A A) + f (fun A => pairEval P A A))
    {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (v : J → ℝ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hw' : ∑ i, w i = 1) (hv' : ∑ i, v i = 1)
    (hx : ∀ A, excess d t A ≤ eigenEntropy w A)
    (hy : ∀ A, excess b s A ≤ eigenEntropy v A) :
    ∀ A, excess d t A = 0 ∧ excess b s A = 0 := by
  obtain ⟨h0,hs,hi⟩ := excess_law h
  obtain ⟨k0,ks,ki⟩ := excess_law k
  have hz : ∀ A, excess d t A + excess b s A = 0 := by
    refine free_vanishing hr ?_ (by simp [h0,k0]) (fun A => add_nonneg (h.lower A) (k.lower A))
      (fun g A => congrArg₂ (· + ·) (hi g A) (ki g A)) ?_ (exchange_cancel h k hpos)
    · intro A B
      linarith [hs A B,ks A B]
    · have hu := (eigen_sublinear w hr.le hw hw').add (eigen_sublinear v hr.le hv hv')
      rw [zero_add] at hu
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
      · exact fun n => div_nonneg (add_nonneg (h.lower _) (k.lower _)) (Nat.cast_nonneg _)
      · intro n
        simp only [add_div]
        exact add_le_add (div_le_div_of_nonneg_right (hx _) (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_right (hy _) (Nat.cast_nonneg _))
  intro A
  constructor <;> linarith [hz A,h.lower A,k.lower A]

end
end Entropy
