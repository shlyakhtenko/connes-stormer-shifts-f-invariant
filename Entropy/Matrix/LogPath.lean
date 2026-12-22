import Entropy.Matrix.Resolvent
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Entropy
open Matrix Real Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def overlap (ρ σ : Density ι) (i j : ι) := Complex.normSq ((relativeU ρ σ).val i j)

def logPath (ρ σ : Density ι) (t : ℝ) :=
  ∑ j, ∑ i, overlap ρ σ i j * weights ρ j * log (weights σ i + t * weights ρ j)

theorem optimizer_trace (ρ σ : Density ι) (t : ℝ) :
    resolventValue ρ σ t =
    ((quotientMatrix ρ σ t)ᴴ * (relativeU ρ σ).val * eigD ρ).trace.re := by
  unfold resolventValue sourceTerm optimizer
  rw [eig_decomp ρ,conjTranspose_mul,conjTranspose_mul,
    ← star_eq_conjTranspose,star_star,← star_eq_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (star (eigU ρ).val)]
  have h (A : Matrix ι ι ℂ) :
      ((eigU ρ).val * A * star (eigU ρ).val).trace = A.trace := by
    rw [trace_mul_cycle,(eigU ρ).property.1,Matrix.one_mul]
  have he : (relativeU ρ σ).val = star (eigU σ).val * (eigU ρ).val := rfl
  rw [he]
  conv_rhs => rw [← h]
  simp only [Matrix.mul_assoc,star_eq_conjTranspose]

theorem resolvent_sum (ρ σ : Density ι) (t : ℝ) :
    resolventValue ρ σ t = ∑ j, ∑ i, overlap ρ σ i j * weights ρ j *
      (weights ρ j / (weights σ i + t * weights ρ j)) := by
  rw [optimizer_trace,Matrix.trace,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [diag_apply,eigD,mul_diagonal,Matrix.mul_apply,Finset.sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_apply,Complex.star_def,quotientMatrix,of_apply,map_mul,
    Complex.conj_ofReal,mul_right_comm (conj _) _ ((relativeU ρ σ).val i j),
    mul_comm (conj _) ((relativeU ρ σ).val i j),Complex.mul_conj]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re,overlap]
  ring

theorem logPath_deriv (ρ σ : Density ι) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logPath ρ σ) (resolventValue ρ σ t) t := by
  rw [resolvent_sum]
  unfold logPath
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
  by_cases h : weights ρ j = 0
  · simp [h]; exact hasDerivAt_const _ _
  have hd := add_pos_of_nonneg_of_pos (weights_nonneg σ i)
    (mul_pos ht (lt_of_le_of_ne (weights_nonneg ρ j) (Ne.symm h)))
  have he := (((hasDerivAt_id' t).mul_const (weights ρ j)).const_add (weights σ i)).log hd.ne'
  simpa only [one_mul] using he.const_mul (overlap ρ σ i j * weights ρ j)
variable [Fintype κ] [DecidableEq κ]

def logGap (ρ σ : Density ι) (η ξ : Density κ) (t : ℝ) :=
  logPath ρ σ t - logPath η ξ t

theorem gap_monotone (ρ σ : Density ι) (η ξ : Density κ)
    (hmn : ∀ {t}, 0 < t → resolventValue η ξ t ≤ resolventValue ρ σ t) :
    MonotoneOn (logGap ρ σ η ξ) (Set.Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (logGap ρ σ η ξ)
      (resolventValue ρ σ t - resolventValue η ξ t) t :=
    (logPath_deriv ρ σ ht).sub (logPath_deriv _ _ ht)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (f' := fun t => resolventValue ρ σ t - resolventValue η ξ t)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
  exact fun t ht => sub_nonneg.mpr (hmn (interior_subset ht))

theorem scalar_path_top {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (w : ℝ) :
    Tendsto (fun t : ℝ => w * p * (log (q + t * p) - log t)) atTop
      (𝓝 (w * p * log p)) := by
  rcases hp.eq_or_lt with h | h
  · subst p; simp
  have ht : Tendsto (fun t : ℝ => q / t + p) atTop (𝓝 p) := by
    simpa using ((tendsto_const_nhds (x := q)).div_atTop
      (tendsto_id (α := ℝ) (x := atTop))).add_const p
  apply ((ht.log h.ne').const_mul (w*p)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
  have hq' := add_pos_of_nonneg_of_pos hq (mul_pos ht' h)
  rw [← log_div hq'.ne' ht'.ne',add_div,mul_div_cancel_left₀ _ ht'.ne']

theorem logPath_top (ρ σ : Density ι) :
    Tendsto (fun t => logPath ρ σ t - log t) atTop (𝓝 (-vonEntropy ρ)) := by
  have h := tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ fun i _ =>
    scalar_path_top (weights_nonneg ρ j) (weights_nonneg σ i) (overlap ρ σ i j)
  have hc (j : ι) : ∑ i, overlap ρ σ i j = 1 := unitary_col _ j
  simp only [← sum_mul,hc,one_mul] at h
  have he : -vonEntropy ρ = ∑ j, weights ρ j * log (weights ρ j) := by
    simp [vonEntropy,spectralSum,negMulLog_eq_neg]
  rw [he]
  apply h.congr'
  refine Eventually.of_forall fun t => ?_
  simp only [logPath,mul_sub,sum_sub_distrib,← sum_mul,hc,one_mul,weights_sum]

def Supported (ρ σ : Density ι) : Prop :=
  ∀ i j, weights σ i = 0 → overlap ρ σ i j * weights ρ j = 0

theorem logPath_zero {ρ σ : Density ι} (hs : Supported ρ σ) :
    ContinuousAt (logPath ρ σ) 0 := by
  unfold logPath
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => ?_
  by_cases h : weights σ i = 0
  · simp only [hs i j h,zero_mul]
    exact tendsto_const_nhds
  apply tendsto_const_nhds.mul
  exact (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).log
    (by simpa using h)

/-- The finite part of relative entropy, used on pairs satisfying Supported. -/
def relEntropy (ρ σ : Density ι) := -vonEntropy ρ - logPath ρ σ 0

theorem relative_of_resolvent {ρ σ : Density ι} {η ξ : Density κ}
    (hmn : ∀ {t}, 0 < t → resolventValue η ξ t ≤ resolventValue ρ σ t)
    (hs : Supported ρ σ)
    (hm : Supported η ξ) :
    relEntropy η ξ ≤ relEntropy ρ σ := by
  have htop : Tendsto (logGap ρ σ η ξ) atTop
      (𝓝 (-vonEntropy ρ - -vonEntropy η)) := by
    apply ((logPath_top ρ σ).sub (logPath_top η ξ)).congr'
    exact Eventually.of_forall fun t => sub_sub_sub_cancel_right _ _ _
  have hzero : Tendsto (logGap ρ σ η ξ) (𝓝[>] (0 : ℝ)) (𝓝 (logGap ρ σ η ξ 0)) :=
    ((logPath_zero hs).sub (logPath_zero hm)).continuousWithinAt
  have hb : logGap ρ σ η ξ 0 ≤ -vonEntropy ρ - -vonEntropy η := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply ge_of_tendsto htop
    filter_upwards [eventually_ge_atTop x] with y hy
    exact gap_monotone ρ σ η ξ hmn hx (lt_of_lt_of_le hx hy) hy
  unfold relEntropy
  unfold logGap at hb
  linarith

theorem relative_partial_trace {ρ σ : Density (ι × κ)} (hs : Supported ρ σ)
    (hm : Supported (marginalA ρ) (marginalA σ)) :
    relEntropy (marginalA ρ) (marginalA σ) ≤ relEntropy ρ σ :=
  relative_of_resolvent (resolvent_mono ρ σ) hs hm

end
end Entropy
