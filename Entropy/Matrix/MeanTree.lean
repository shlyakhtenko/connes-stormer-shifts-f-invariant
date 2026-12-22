import Entropy.Matrix.MeanInformation
namespace Entropy
open Filter Topology MeasureTheory FreeGroup
noncomputable section
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  (μ : Measure Ω) (h k : Ω → Finset (FreeGroup ι) → ℝ)
  (hh : ∀ A, Integrable (fun x => h x A) μ)
  (hk : ∀ A, Integrable (fun x => k x A) μ)

include hh hk in
theorem mean_complementary_tree
    (hs : ∀ᵐ x ∂μ, Submodular (h x) ∧ Submodular (k x) ∧ h x ∅ = 0 ∧ k x ∅ = 0 ∧
      (∀ A, IsLUB (infoSet (h x) A Set.univ) (h x A + k x A)) ∧
      (∀ A, IsLUB (infoSet (k x) A Set.univ) (k x A + h x A)) ∧
      ∀ A U V, Disjoint A U → Disjoint A V → Disjoint U V →
        siteInfo (h x) A U + siteInfo (k x) A V ≤ h x A + k x A)
    (hi : ∀ g A, meanSite μ h (leftSet g A) = meanSite μ h A)
    (hj : ∀ g A, meanSite μ k (leftSet g A) = meanSite μ k A) :
    (∀ r, 0 ≤ F shift (fun A => meanSite μ h A + meanSite μ k A) (ball ι r)) ∧
      f (meanSite μ h) ≠ ⊥ ∧ f (meanSite μ k) ≠ ⊥ ∧
      0 ≤ f (meanSite μ h) + f (meanSite μ k) := by
  letI : Countable (FreeGroup ι) := Function.Injective.countable FreeGroup.toWord_injective
  refine complementary_tree _ _ (mean_submodular μ h hh (hs.mono fun _ hx => hx.1))
    (mean_submodular μ k hk (hs.mono fun _ hx => hx.2.1)) ?_ (fun i => hi (of i))
    (fun i => hj (of i)) ?_ ?_ ?_
  · exact (integral_congr_ae (hs.mono fun _ hx => hx.2.2.1)).trans (integral_zero _ _)
  · intro A
    exact mean_mass μ h k hh hk A
      (hs.mono fun _ hx => ⟨hx.1,hx.2.2.1,hx.2.2.2.2.1 A⟩)
  · intro A
    rw [add_comm]
    exact mean_mass μ k h hk hh A
      (hs.mono fun _ hx => ⟨hx.2.1,hx.2.2.2.1,hx.2.2.2.2.2.1 A⟩)
  intro A U V hu hv hd
  have a := mean_info_integrable μ h hh A U
  have b := mean_info_integrable μ k hk A V
  rw [mean_info μ h hh,mean_info μ k hk,← integral_add a b,meanSite,meanSite,
    ← integral_add (hh A) (hk A)]
  exact integral_mono_ae (a.add b) ((hh A).add (hk A))
    (hs.mono fun _ hx => hx.2.2.2.2.2.2 A U V hu hv hd)
end
end Entropy
