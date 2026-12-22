import Entropy.Tree.Inclusion

namespace Entropy
open MeasureTheory
noncomputable section
variable {G : Type} [Countable G] (μ : Measure (Set G))

def defectHit (V : Set G) (K F : Finset G) : Set (Set G) :=
  {S | ∃ x ∈ F, x ∈ V ∧ x ∉ K ∧ x ∈ S}

theorem defects_infinite
    (h : ∀ K : Finset G, (⨅ F : Finset G, μ (defectHit Set.univ K F)ᶜ) = 0) :
    ∀ᵐ S ∂μ, S.Infinite := by
  classical
  have ht : ∀ᵐ S ∂μ, ∀ K : Finset G, ¬ S ⊆ ↑K := by
    apply ae_all_iff.mpr
    intro K
    rw [ae_iff,← nonpos_iff_eq_zero,← h K]
    apply le_iInf
    intro F
    apply measure_mono
    intro S hS
    have hs : S ⊆ ↑K := not_not.mp hS
    rintro ⟨x,_,_,hx,hxS⟩
    exact hx (hs hxS)
  filter_upwards [ht] with S hS
  intro hfin
  obtain ⟨K,hK⟩ := hfin.exists_finset_coe
  exact hS K hK.ge

theorem defects_finite_on (V : Set G)
    (h : (⨅ K : Finset G, ⨆ F : Finset G, μ (defectHit V K F)) = 0) :
    ∀ᵐ S ∂μ, (S ∩ V).Finite := by
  classical
  rw [ae_iff,← nonpos_iff_eq_zero,← h]
  apply le_iInf
  intro K
  have hm : Monotone (defectHit V K) := by
    rintro F H h S ⟨x,hx,hx'⟩
    exact ⟨x,h hx,hx'⟩
  rw [← hm.measure_iUnion]
  apply measure_mono
  intro S hS
  by_contra hn
  apply hS
  apply K.finite_toSet.subset
  rintro x ⟨hx,hV⟩
  by_contra hk
  exact hn (Set.mem_iUnion.mpr ⟨{x},x,Finset.mem_singleton_self _,hV,hk,hx⟩)

end
end Entropy
