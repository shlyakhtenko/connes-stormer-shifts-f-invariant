import Entropy.Matrix.FiniteNameLaw
import Entropy.Matrix.NameShift

namespace Entropy
open MeasureTheory MeasurableSpace Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] labelShift
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I]
  [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] {M : AlgebraData}
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)
  (τ : M →ₗ[ℂ] ℂ) (h1 : τ 1 = 1) (hp : ∀ x, 0 ≤ (τ (star x * x)).re)
  (hi : ∀ g x, τ (α g x) = τ x)
include h1 hp hi

theorem orbit_name_law :
    ∃ μ : Measure (FreeGroup ι → I), IsProbabilityMeasure μ ∧
      (∀ g : FreeGroup ι, MeasurePreserving (fun x => g • x) μ μ) ∧
      GeneratesModuloNull ι μ (fun x => x 1) ∧
      (∀ A w, μ.real (nameEvent A w) = (τ (orbitWord α P A w)).re) ∧
      partitionRate ι μ (fun x => x 1) = orbitRate α τ P := by
  let p := fun (A : Finset (FreeGroup ι)) (w : Config A I) => (τ (orbitWord α P A w)).re
  have hn (A w) : 0 ≤ p A w := by
    have h := hp (orbitWord α P A w)
    rw [orbit_adj,orbit_ortho,if_pos rfl] at h
    exact h
  have ht (A) : ∑ w, p A w = 1 := by
    unfold p
    rw [← Complex.re_sum,← map_sum,orbit_total,h1,Complex.one_re]
  have hm {A B F : Finset (FreeGroup ι)} (hd : Disjoint A B) (he : A ∪ B = F) (w : Config A I) :
      ∑ v : Config B I, p F (mergeConfig hd he (w,v)) = p A w := by
    unfold p
    simp only [orbit_split,← Complex.re_sum,← map_sum,← Finset.mul_sum,orbit_total,mul_one]
  letI : Countable (FreeGroup ι) := Function.Injective.countable FreeGroup.toWord_injective
  obtain ⟨μ,hμ,hw⟩ := name_law (fun A w => ENNReal.ofReal (p A w)) (finite_name_law p hn ht hm)
  have hr (A w) : μ.real (nameEvent A w) = p A w := by
    rw [measureReal_def,hw,ENNReal.toReal_ofReal (hn _ _)]
  refine ⟨μ,hμ,name_preserving μ ?_,?_,hr,?_⟩
  · intro g A w
    have hs (a : FreeGroup ι) (i j : I) :
        (orbitSites α P).unit (Equiv.mulLeft g a) i j = α g ((orbitSites α P).unit a i j) := by
      change α (g*a) (P.atom i) = α g (α a (P.atom i))
      rw [map_mul]; rfl
    rw [hw,hw]
    simp only [p,orbitWord,tensorWord_shift (orbitSites α P) _ _ hs,hi]
  · intro s hs
    refine ⟨s,?_,Filter.EventuallyEq.rfl⟩
    have e : itinerary (ι := ι) (fun x : FreeGroup ι → I => x 1) = fun g x => x g := by
      funext g x
      change x ((g⁻¹)⁻¹ * 1) = x g
      simp
    rw [e,← words_generate,← names_generate]
    exact hs
  unfold partitionRate orbitRate
  congr 1
  funext A
  apply congrArg spectralSum
  funext w
  have e : wordEvent (itinerary (ι := ι) (fun x : FreeGroup ι → I => x 1)) A w = nameEvent A w := by
    ext x
    change (∀ i : A, x ((i.val⁻¹)⁻¹ * 1) = w i) ↔ ∀ i : A, x i = w i
    simp
  rw [e,hr]

end
end Entropy
