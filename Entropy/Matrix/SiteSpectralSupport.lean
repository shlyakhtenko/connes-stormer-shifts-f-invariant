import Entropy.Tree.ChartNonvanishing
namespace Entropy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G : Type} [Group G] [Countable G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lemma 7.4, on each embedding with compatible charts, simultaneously for all unit vectors.
The random set records the zero outcomes of the state-vector projections. -/
theorem site_spectral_support (e : ℕ ↪ RankTwo) (f : ℕ → G) (hf : Function.Surjective f)
    (h₀ : f 0 = 1) (i : RankTwo → G) (hi : i 1 = 1) (hj : Function.Injective i)
    (p : Set G → H →L[ℂ] H) (hp : LocalProjection p)
    (Q : G → H →L[ℂ] H) (hc : ∀ a b, Commute (Q a) (Q b))
    (c : ∀ n, SiteChart (enlargement f i (n+1)) p Q)
    (ξ : H) (hx : ‖ξ‖ = 1) :
    let D := fun a => 1 - Q a
    ∃ μ : Measure (Set G), IsProbabilityMeasure μ ∧
      (∀ A, μ (inclusionEvent A) =
        ENNReal.ofReal (‖projFamilyProd D (complement_commute Q hc) A ξ‖ ^ 2)) ∧
      (∀ᵐ S ∂μ, ∀ n, (S ∩ enlargement f i n).Finite) ∧
      ((∀ K : Finset G, p (↑K)ᶜ ξ = 0) → ∀ᵐ S ∂μ, S.Infinite) := by
  intro D
  have hs (a : G) (v w : H) : ⟪D a v,w⟫_ℂ = ⟪v,D a w⟫_ℂ := by
    obtain ⟨n,hn⟩ := (enlargement_eventually f i hf hi a).exists
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,
      inner_sub_right,(c n).symm a hn]
  have hd (a : G) (v : H) : D a (D a v) = D a v := by
    obtain ⟨n,hn⟩ := (enlargement_eventually f i hf hi a).exists
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,
      (c n).idem a hn,sub_self,sub_zero]
  have hcom := complement_commute Q hc
  obtain ⟨μ,hμ,he⟩ := projection_law D hcom ξ hx hs hd
  refine ⟨μ,hμ,he,ae_all_iff.mpr fun n => defects_finite_on μ _ ?_,?_⟩
  · apply local_support_bound D hcom hs hd μ ξ he
    apply (c n).dense.mono
    rintro v ⟨K,hK⟩
    refine ⟨K,fun a ha hk => ?_⟩
    simp [D,hK a (enlargement_mono f i (Nat.le_succ n) ha) hk]
  intro hz
  apply defects_infinite μ
  intro K
  have h := cofinite_support_bound D hcom hs hd μ ξ he K (p (↑K)ᶜ) (hp.symm _) (by
    intro z h
    apply chart_cofinite e f hf h₀ i hi hj hp c K z
    intro a ha
    exact (sub_eq_zero.mp (show z - Q a z = 0 from h a ha)).symm)
  exact nonpos_iff_eq_zero.mp (by simpa [hz K] using h)
end
end Entropy
