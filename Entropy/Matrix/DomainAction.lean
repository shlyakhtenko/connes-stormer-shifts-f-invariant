import Entropy.Matrix.DomainProcess
import Entropy.Matrix.BowenChannels
namespace Entropy
open MeasureTheory MeasurableSpace FreeGroup
noncomputable section
variable {ι : Type} [DecidableEq ι] (i : ι)
local notation "Z" => Multiplicative ℤ
local notation "G" => FreeGroup ι

instance domainProbability : IsProbabilityMeasure domainLaw := by
  unfold domainLaw
  infer_instance

abbrev domainAction : MulAction G (Z → Bool) where
  smul g x j := x ((domainMap i g)⁻¹ * j)
  one_smul x := by funext j; change x ((domainMap i 1)⁻¹ * j) = x j; simp
  mul_smul g h x := by funext j; change x ((domainMap i (g*h))⁻¹ * j) = x ((domainMap i h)⁻¹ * ((domainMap i g)⁻¹ * j)); simp [mul_assoc]

theorem domain_preserves (g : G) :
    letI := domainAction i
    MeasurePreserving (fun x : Z → Bool => g • x) domainLaw domainLaw := by
  letI := domainAction i
  let e := Equiv.mulLeft (domainMap i g)
  have he : (fun x : Z → Bool => g • x) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => Bool) e) := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    funext x j
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [Equiv.piCongrLeft_apply_apply]
    change x ((domainMap i g)⁻¹ * (domainMap i g * k)) = x k
    simp
  rw [he]
  exact ⟨(MeasurableEquiv.piCongrLeft _ e).measurable,
    Measure.infinitePi_map_piCongrLeft (fun _ => domainCoin) e⟩

theorem domain_itinerary :
    letI := domainAction i
    itinerary (ι := ι) (fun x : Z → Bool => x 1) = domainCoordinate i := by
  letI := domainAction i
  funext g x
  change x ((domainMap i g⁻¹)⁻¹ * 1) = x (domainMap i g)
  simp

theorem domain_onto : Function.Surjective (domainMap i) := by
  intro z
  refine ⟨of i ^ z.toAdd,?_⟩
  apply Multiplicative.toAdd.injective
  simp [domainMap]

theorem domain_generates :
    letI := domainAction i
    GeneratesModuloNull ι domainLaw (fun x : Z → Bool => x 1) := by
  letI := domainAction i
  intro s hs
  refine ⟨s,?_,Filter.EventuallyEq.rfl⟩
  rw [domain_itinerary i]
  let m := generateFrom (coordinateEvents (domainCoordinate i))
  have hm : @Measurable _ _ m MeasurableSpace.pi (id : (Z → Bool) → (Z → Bool)) := by
    apply measurable_pi_iff.mpr
    intro j t _
    obtain ⟨g,rfl⟩ := domain_onto i j
    have he : (fun x : Z → Bool => id x (domainMap i g)) ⁻¹' t =
        ⋃ k : t, {x : Z → Bool | x (domainMap i g) = k.val} := by ext; simp
    rw [he]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_generateFrom ⟨g,k.val,rfl⟩
  exact hm hs

theorem domain_partition [Fintype ι] (hr : 1 < Fintype.card ι) :
    letI := domainAction i
    probabilityInvariant (domain_preserves i) = some ⊥ := by
  letI := domainAction i
  have hp (k : Bool) : MeasurableSet {x : Z → Bool | x 1 = k} :=
    (show Measurable (fun x : Z → Bool => x 1) by fun_prop) (measurableSet_singleton k)
  rw [bowen_recovery (domain_preserves i) (fun x => x 1) hp (domain_generates i),
    partitionRate,domain_itinerary i]
  simp_rw [domain_word_entropy i]
  rw [domain_entropy_bot i hr]
end
end Entropy
