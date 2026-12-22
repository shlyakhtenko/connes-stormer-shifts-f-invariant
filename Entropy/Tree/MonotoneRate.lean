import Entropy.Tree.ConditionalLimit
namespace Entropy
open Filter Topology Finset
noncomputable section

/-- The infimum defining f is determined by the net limit for bounded increasing data. -/
theorem monotone_label_rate {ι : Type} [DecidableEq ι] [Fintype ι]
    (hr : 1 ≤ Fintype.card ι) {d : Finset (FreeGroup ι) → ℝ}
    (hm : Monotone d) {l : ℝ} (hl : Tendsto d atTop (𝓝 l)) :
    f d = (((1 - (Fintype.card ι : ℝ)) * l : ℝ) : EReal) := by
  have h := ((hl.comp balls_top).const_mul (1 - 2*(Fintype.card ι : ℝ))).add
    (tendsto_finsetSum univ fun i _ => hl.comp (expanded_top i))
  rw [sum_const,card_univ,nsmul_eq_mul,show (1 - 2*(Fintype.card ι : ℝ))*l +
    Fintype.card ι*l = (1-(Fintype.card ι : ℝ))*l by ring] at h
  apply le_antisymm
  · apply ge_of_tendsto (EReal.tendsto_coe.mpr h)
    exact Eventually.of_forall fun n => iInf_le
      (fun A : {A : Finset (FreeGroup ι) // Rooted A} => (F shift d A.val : EReal))
      ⟨_,ball_rooted n⟩
  apply le_iInf
  rintro ⟨A,_⟩
  apply EReal.coe_le_coe_iff.mpr
  have hd : d A ≤ l := ge_of_tendsto hl (by
    filter_upwards [eventually_ge_atTop A] with B hB; exact hm hB)
  have hs := sum_le_sum (s := univ) (f := fun _ : ι => d A)
    (g := fun i => d (expand shift i A)) (fun i _ => hm subset_union_left)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have hh : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  change _ ≤ F shift d A
  unfold F
  linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hd)]
end
end Entropy
