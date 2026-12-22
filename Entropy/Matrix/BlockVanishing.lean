import Entropy.Matrix.MeanExchange

namespace Entropy
open Filter Topology Real
noncomputable section
local notation "D" => Finset RankTwo

theorem block_error_vanishing
    {L P : Finset (RankTwo ⊕ RankTwo) → ℝ} {c d a b : D → ℝ} {s t : ℝ}
    (h : ExchangeSide L c d s t) (k : ExchangeSide P a b t s)
    (hpos : 0 ≤ f (fun A => pairEval L A A) + f (fun A => pairEval P A A))
    (m : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ A, excess d t A + excess b s A ≤ C * log (1 + m * size A)) :
    ∀ A, excess d t A = 0 ∧ excess b s A = 0 := by
  have hr : 1 < Fintype.card (Fin 2) := by simp
  obtain ⟨h0,hs,hi⟩ := excess_law h
  obtain ⟨k0,ks,ki⟩ := excess_law k
  have hz : ∀ A, excess d t A + excess b s A = 0 := by
    refine free_vanishing hr ?_ (by simp [h0,k0]) (fun A => add_nonneg (h.lower A) (k.lower A))
      (fun g A => congrArg₂ (· + ·) (hi g A) (ki g A)) ?_ (exchange_cancel h k hpos)
    · intro A B
      linarith [hs A B,ks A B]
    have hv := volume_top (ι := Fin 2) (by norm_num)
    have hl := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (show Tendsto (fun n => size (ball (Fin 2) n) + 1) atTop atTop from
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hv)
    have hu : Tendsto (fun n => C * m * log (size (ball (Fin 2) n) + 1) /
        size (ball (Fin 2) n)) atTop (𝓝 0) := by
      simpa [Function.comp_def,← mul_div_assoc] using hl.const_mul (C * m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => div_nonneg (add_nonneg (h.lower _) (k.lower _)) (Nat.cast_nonneg _)) ?_
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (hb _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    have ha : 0 ≤ size (ball (Fin 2) n) := Nat.cast_nonneg _
    rw [add_comm (size _),← Real.log_pow]
    exact Real.log_le_log (by positivity) (one_add_mul_le_pow (by linarith) m)
  intro A
  constructor <;> linarith [hz A,h.lower A,k.lower A]
end
end Entropy
