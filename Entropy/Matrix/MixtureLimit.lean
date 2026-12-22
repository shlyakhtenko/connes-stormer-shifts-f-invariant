import Entropy.Matrix.DirectedIntegral
namespace Entropy
open Matrix VonNeumannAlgebra Filter MeasureTheory Set Topology
noncomputable section
variable {H I κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Fintype κ] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (v : H) (B : VonNeumannAlgebra H) (w : κ → H)

def mixtureCost (r t : ℝ) (x : H →L[ℂ] H) :=
  (1-r) * siteCost f v t x + r * ∑ k, siteCost f (w k) t x

def mixtureInf (r t : ℝ) :=
  sInf (mixtureCost f v w r t '' (B : Set (H →L[ℂ] H)))

def mixtureKernel (r s : ℝ) :=
  ((1-s) - mixtureInf f v B w r (max ((1-s)/s) 0)) / (s*(1-s))

def mixtureDivergence (r : ℝ) := ∫ s in Ioo (0:ℝ) 1, mixtureKernel f v B w r s

theorem mixture_cost_lower {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ Icc (0:ℝ) 1)
    (x : H →L[ℂ] H) (hx : x ∈ B) :
    (1-r) * siteInf f v B t ≤ mixtureCost f v w r t x :=
  le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (site_inf_le f v B ht x hx)
    (sub_nonneg.mpr hr.2)) (mul_nonneg hr.1 (Finset.sum_nonneg fun _ _ => cost_nonneg f _ ht x))

theorem mixture_inf_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun r => mixtureInf f v B w r t) (𝓝[>] (0:ℝ)) (𝓝 (siteInf f v B t)) := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with r h k using ⟨le_of_lt h,le_of_lt k⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    have h : Tendsto (fun r : ℝ => (1-r) * siteInf f v B t) (𝓝[>] 0)
        (𝓝 (siteInf f v B t)) := by
      simpa using (show Continuous (fun r : ℝ => (1-r) * siteInf f v B t) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    filter_upwards [hr,h.eventually (Ioi_mem_nhds ha)] with r h₁ h₂
    refine lt_of_lt_of_le h₂ (le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_)
    rintro _ ⟨x,hx,rfl⟩
    exact mixture_cost_lower f v B w ht h₁ x hx
  intro a ha
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (show (siteCost f v t '' (B : Set (H →L[ℂ] H))).Nonempty from ⟨_,0,B.zero_mem,rfl⟩) ha
  have h : Tendsto (fun r => mixtureCost f v w r t x) (𝓝[>] (0:ℝ)) (𝓝 (siteCost f v t x)) := by
    unfold mixtureCost
    simpa using (show Continuous (fun r : ℝ => (1-r) * siteCost f v t x +
      r * ∑ k, siteCost f (w k) t x) by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [hr,h.eventually (Iio_mem_nhds he)] with r h₁ h₂
  refine lt_of_le_of_lt (csInf_le ⟨(1-r)*siteInf f v B t,?_⟩ ⟨x,hx,rfl⟩) h₂
  rintro _ ⟨y,hy,rfl⟩
  exact mixture_cost_lower f v B w ht h₁ y hy

def RealizesMixture (r : ℝ) : Prop :=
  ∃ (K : Type) (_ng : NormedAddCommGroup K) (_ip : InnerProductSpace ℂ K) (_cp : CompleteSpace K)
    (g : Matrix I I ℂ →⋆ₐ[ℂ] (K →L[ℂ] K)) (u : K) (C : VonNeumannAlgebra K),
    ‖u‖ = 1 ∧ ∀ t, 0 ≤ t → mixtureInf f v B w r t = siteInf g u C t

theorem mixture_kernel_eq {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : Matrix I I ℂ →⋆ₐ[ℂ] (K →L[ℂ] K)) (u : K) (C : VonNeumannAlgebra K) (r : ℝ)
    (he : ∀ t, 0 ≤ t → mixtureInf f v B w r t = siteInf g u C t) :
    mixtureKernel f v B w r = siteKernel g u C := by
  funext s
  unfold mixtureKernel siteKernel
  rw [he _ (le_max_right _ _)]

theorem mixture_divergence_limit [Nonempty I]
    (hr : ∀ᶠ r in 𝓝[>] (0:ℝ), RealizesMixture f v B w r) :
    Tendsto (mixtureDivergence f v B w) (𝓝[>] (0:ℝ)) (𝓝 (siteDivergence f v B)) := by
  have hdim : 1 ≤ (Fintype.card I : ℝ)^2 := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := mixtureKernel f v B w) (f := siteKernel f v B)
    (μ := volume.restrict (Ioo (0:ℝ) 1)) (logBound (Fintype.card I ^ 2 : ℝ))
    ?_ ?_ ((log_bound_integrable hdim).mono_set Ioo_subset_Icc_self) ?_
  · filter_upwards [hr] with r h
    obtain ⟨K,ng,ip,cp,g,u,C,_,he⟩ := h
    rw [mixture_kernel_eq f v B w g u C r he]
    exact (kernel_measurable g u C).aestronglyMeasurable
  · filter_upwards [hr] with r h
    obtain ⟨K,ng,ip,cp,g,u,C,hu,he⟩ := h
    rw [mixture_kernel_eq f v B w g u C r he]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    obtain ⟨hp,hq⟩ := kernel_bounds g u C hu s hs
    rwa [Real.norm_eq_abs,abs_of_nonneg hp]
  exact Eventually.of_forall fun s =>
    (tendsto_const_nhds.sub (mixture_inf_limit f v B w _ (le_max_right ((1-s)/s) 0))).div_const _
end
end Entropy
