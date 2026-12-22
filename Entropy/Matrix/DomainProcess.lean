import Entropy.Matrix.LabelShift
import Entropy.Tree.DomainExchange

namespace Entropy
open Finset MeasureTheory
noncomputable section
variable {ι : Type} [DecidableEq ι] (i : ι)
local notation "Z" => Multiplicative ℤ
local notation "G" => FreeGroup ι

def domainCoin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

instance domainCoin_probability : IsProbabilityMeasure domainCoin := by
  constructor
  simp [domainCoin,ENNReal.inv_two_add_inv_two]

theorem domain_coin_mass (x : Bool) : domainCoin.real {x} = 1/2 := by
  cases x <;> simp [domainCoin,Measure.real,ENNReal.toReal_inv,one_div]

def domainLaw := Measure.infinitePi (fun _ : Z => domainCoin)

def domainCoordinate (g : G) (x : Z → Bool) := x (domainMap i g)

def domainRepeat (A : Finset G) (w : Config (A.image (domainMap i)) Bool) : Config A Bool :=
  fun g => w ⟨domainMap i g,mem_image_of_mem _ g.property⟩

theorem domain_repeat_injective (A : Finset G) : Function.Injective (domainRepeat i A) := by
  intro u v h
  funext z
  obtain ⟨z,hz⟩ := z
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
  exact congrFun h ⟨g,hg⟩

theorem domain_word_mass (A : Finset G) (w : Config (A.image (domainMap i)) Bool) :
    domainLaw.real (wordEvent (domainCoordinate i) A (domainRepeat i A w)) =
      ∏ j : ↥(A.image (domainMap i)), (fun _ : Bool => (1:ℝ)/2) (w j) := by
  let B := A.image (domainMap i)
  have he : wordEvent (domainCoordinate i) A (domainRepeat i A w) =
      B.restrict ⁻¹' ({w} : Set (Config B Bool)) := by
    ext x
    change (∀ g : A, domainCoordinate i g x = domainRepeat i A w g) ↔ B.restrict x = w
    constructor
    · intro h
      funext z
      obtain ⟨z,hz⟩ := z
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
      exact h ⟨g,hg⟩
    intro h g
    exact congrFun h ⟨domainMap i g,mem_image_of_mem _ g.property⟩
  rw [he,Measure.real,← Measure.map_apply (by fun_prop) (measurableSet_singleton w),
    domainLaw,Measure.infinitePi_map_restrict,Measure.pi_singleton,ENNReal.toReal_prod]
  exact prod_congr rfl (fun j _ => domain_coin_mass (w j))

theorem domain_word_entropy (A : Finset G) :
    spectralSum (fun w => domainLaw.real (wordEvent (domainCoordinate i) A w)) =
      domainEntropy i A := by
  classical
  let B := A.image (domainMap i)
  let q := fun _ : Bool => (1:ℝ)/2
  have hq : ∑ j, q j = 1 := by simp [q]
  have hlog : spectralSum q = Real.log 2 := by
    simp [spectralSum,q,Real.negMulLog]
  rw [show domainEntropy i A = size B * spectralSum q by rw [hlog]; rfl,
      ← word_mass_entropy q hq]
  unfold spectralSum
  symm
  refine Fintype.sum_of_injective (domainRepeat i A) (domain_repeat_injective i A) _ _ ?_ ?_
  · intro w hw
    have he : wordEvent (domainCoordinate i) A w = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hw ⟨B.restrict x,funext hx⟩
    simp [he]
  intro w
  exact congrArg Real.negMulLog (domain_word_mass i A w).symm
end
end Entropy
