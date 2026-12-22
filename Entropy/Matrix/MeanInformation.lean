import Entropy.Tree.ComplementaryTree
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Entropy
open Filter Topology MeasureTheory Finset
noncomputable section
variable {G Ω : Type} [DecidableEq G] [MeasurableSpace Ω] (μ : Measure Ω)
  (h k : Ω → Finset G → ℝ)
  (hh : ∀ A, Integrable (fun x => h x A) μ)
  (hk : ∀ A, Integrable (fun x => k x A) μ)

def meanSite (A : Finset G) := ∫ x, h x A ∂μ

include hh in
theorem mean_info_integrable (A U : Finset G) :
    Integrable (fun x => siteInfo (h x) A U) μ :=
  ((hh A).add (hh U)).sub (hh (A ∪ U))

include hh in
theorem mean_info (A U : Finset G) :
    siteInfo (meanSite μ h) A U = ∫ x, siteInfo (h x) A U ∂μ := by
  unfold siteInfo meanSite
  rw [← integral_add (hh A) (hh U)]
  exact (integral_sub ((hh A).add (hh U)) (hh (A ∪ U))).symm

include hh in
theorem mean_submodular (hs : ∀ᵐ x ∂μ, Submodular (h x)) :
    Submodular (meanSite μ h) := by
  intro A B
  unfold meanSite
  rw [← integral_add (hh _) (hh _),← integral_add (hh _) (hh _)]
  exact integral_mono_ae ((hh _).add (hh _)) ((hh _).add (hh _))
    (hs.mono fun x hx => hx A B)

theorem info_exhausts (a : Finset G → ℝ) (hs : Submodular a)
    (A : Finset G) (b : ℝ) (hb : IsLUB (infoSet a A Set.univ) b) :
    Tendsto (fun F => siteInfo a A (F \ A)) atTop (𝓝 b) := by
  have hm : Monotone (fun F : Finset G => siteInfo a A (F \ A)) := by
    intro U V huv
    exact info_monotone a hs A (sdiff_subset_sdiff huv (Subset.refl A)) sdiff_disjoint.symm
  apply tendsto_atTop_isLUB hm
  have he : Set.range (fun F : Finset G => siteInfo a A (F \ A)) = infoSet a A Set.univ := by
    ext z
    constructor
    · rintro ⟨F,rfl⟩
      exact ⟨F \ A,sdiff_disjoint.symm,Set.subset_univ _,rfl⟩
    rintro ⟨F,hf,_,rfl⟩
    exact ⟨F,congrArg (siteInfo a A) (sdiff_eq_self_of_disjoint hf.symm)⟩
  rwa [he]

include hh hk in
theorem mean_mass [Countable G] (A : Finset G)
    (hs : ∀ᵐ x ∂μ, Submodular (h x) ∧ h x ∅ = 0 ∧
      IsLUB (infoSet (h x) A Set.univ) (h x A + k x A)) :
    IsLUB (infoSet (meanSite μ h) A Set.univ) (meanSite μ h A + meanSite μ k A) := by
  have hi := (hh A).add (hk A)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := atTop) (F := fun F x => siteInfo (h x) A (F \ A))
    (f := fun x => h x A + k x A) (fun x => h x A + k x A)
    (Eventually.of_forall fun F => (mean_info_integrable μ h hh A _).aestronglyMeasurable)
    (Eventually.of_forall fun F => hs.mono fun x hx => by
      have hn := info_monotone (h x) hx.1 A (empty_subset (F \ A)) sdiff_disjoint.symm
      rw [show siteInfo (h x) A ∅ = 0 by simp [siteInfo,hx.2.1]] at hn
      rw [Real.norm_of_nonneg hn]
      exact hx.2.2.1 ⟨_,sdiff_disjoint.symm,Set.subset_univ _,rfl⟩)
    hi (hs.mono fun x hx => info_exhausts _ hx.1 A _ hx.2.2)
  rw [integral_add (hh A) (hk A)] at ht
  constructor
  · rintro z ⟨F,hf,_,rfl⟩
    rw [mean_info μ h hh,meanSite,meanSite,← integral_add (hh A) (hk A)]
    exact integral_mono_ae (mean_info_integrable μ h hh A F) hi
      (hs.mono fun x hx => hx.2.2.1 ⟨F,hf,Set.subset_univ _,rfl⟩)
  intro y hy
  apply le_of_tendsto ht
  exact Eventually.of_forall fun F => hy ⟨F \ A,sdiff_disjoint.symm,Set.subset_univ _,
    mean_info μ h hh A _⟩
end
end Entropy
