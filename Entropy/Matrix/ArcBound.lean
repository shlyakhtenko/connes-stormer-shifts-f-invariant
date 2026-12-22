import Entropy.Matrix.ArcScalar
namespace Entropy
noncomputable section
open Set MeasureTheory Filter Topology Polynomial.Chebyshev
set_option maxHeartbeats 800000
variable {d t s a b : ℝ}

theorem arcMass : (∫ t in (-1:ℝ)..1, (arcF t)⁻¹) = Real.pi := by
  have h := integral_measureT_eq_integral_cos (f := fun _ => 1)
  rw [integral_measureT] at h
  simpa [arcF] using h

theorem arcInt : IntervalIntegrable (fun x => (arcF x)⁻¹) volume (-1) 1 :=
  by simpa [arcF, Real.sqrt_inv] using intervalIntegrable_sqrt_one_sub_sq_inv

theorem arcDensityInt (n : ℕ) : IntervalIntegrable (arcDensity n) volume (-1) 1 :=
  arcInt.continuousOn_mul (by fun_prop)

theorem arcBound (n : ℕ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ x in a..b, arcDensity n x| ≤ Real.pi := by
  have hi := arcInt.mono_set (c := a) (d := b) (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb)
  rw [← Real.norm_eq_abs, ← arcMass]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le hab ?_ hi)
    (intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun x => inv_nonneg.mpr (Real.sqrt_nonneg _)) arcInt)
  refine Eventually.of_forall fun x hx => ?_
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  rw [arcDensity, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg
    (show 0 ≤ (arcF x)⁻¹ from inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (pow_le_one₀ (abs_nonneg _) hx')

theorem arcMean_bound (n : ℕ) (hd : |d| ≤ 1) (hs : 0 ≤ s) (hs' : s < 1) :
    |arcMean n s d| ≤ Real.pi := by
  rcases hd.eq_or_lt with he|he
  · have hz : arcF d = 0 := by unfold arcF; rw [← sq_abs d, he]; simp
    simpa [arcMean, arcKernel, hz] using Real.pi_pos.le
  have ht : |-s| < 1 := by rwa [abs_neg, abs_of_nonneg hs]
  have hu : |s| < 1 := by rwa [abs_of_nonneg hs]
  rw [arcSub n he hs hs']
  refine arcBound n (abs_lt.mp (arcK_lt he ht)).1.le ?_ (abs_lt.mp (arcK_lt he hu)).2.le
  unfold arcK
  rw [div_le_div_iff₀ (arcDen_pos he.le ht) (arcDen_pos he.le hu)]
  nlinarith [mul_nonneg hs (arcSq_pos he).le]

end
end Entropy
