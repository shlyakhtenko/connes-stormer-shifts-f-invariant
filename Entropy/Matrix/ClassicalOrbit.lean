import Entropy.Matrix.OrbitNameLaw
import Entropy.Matrix.Recovery

namespace Entropy
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000
attribute [local instance] labelShift
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I]
  {M : AlgebraData} (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)
  (τ : M →ₗ[ℂ] ℂ)

/-- Classical models of the orbit partition are required to realize every
finite word with its trace, with no positive-mass assumption on individual words. -/
def classicalOrbitValue (z : EReal) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : MulAction (FreeGroup ι) Ω)
    (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (mp : ∀ g : FreeGroup ι, MeasurePreserving (fun x : Ω => g • x) μ μ) (p : Ω → I),
    (∀ i, MeasurableSet {x | p x = i}) ∧ GeneratesModuloNull ι μ p ∧
    (∀ A w, μ.real (wordEvent (itinerary (ι := ι) p) A w) = (τ (orbitWord α P A w)).re) ∧
    probabilityInvariant mp = some z

theorem classical_orbit_iff (h1 : τ 1 = 1) (hp : ∀ x, 0 ≤ (τ (star x * x)).re)
    (hi : ∀ g x, τ (α g x) = τ x) (z : EReal) :
    classicalOrbitValue α P τ z ↔ orbitRate α τ P = z := by
  haveI : Nonempty I := by
    by_contra! h
    have h' := congrArg τ P.total
    rw [Finset.sum_of_isEmpty,map_zero,h1] at h'
    exact zero_ne_one h'
  constructor
  · rintro ⟨Ω,m,r,μ,hμ,mp,p,hp',hg,hw,hz⟩
    rw [bowen_recovery mp p hp' hg] at hz
    have he := Option.some.inj hz
    unfold partitionRate at he
    simp only [hw] at he
    exact he
  intro hz
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  obtain ⟨μ,hμ,mp,hg,hw,he⟩ := orbit_name_law α P τ h1 hp hi
  have hmeas (i : I) : MeasurableSet {x : FreeGroup ι → I | x 1 = i} :=
    (show Measurable (fun x : FreeGroup ι → I => x 1) from measurable_pi_apply _) (measurableSet_singleton i)
  refine ⟨FreeGroup ι → I,inferInstance,labelShift,μ,hμ,mp,fun x => x 1,hmeas,hg,?_,?_⟩
  · intro A w
    have e : itinerary (ι := ι) (fun x : FreeGroup ι → I => x 1) = fun g x => x g := by
      funext g x
      change x ((g⁻¹)⁻¹ * 1) = x g
      simp
    rw [e]
    exact hw A w
  exact (bowen_recovery mp _ hmeas hg).trans (congrArg some (he.trans hz))

end
end Entropy
