import Entropy.Matrix.DomainContinuous
import Entropy.Matrix.FunctionModel
namespace Entropy
open MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 1600000
local notation "Ω" => Multiplicative ℤ → Bool
variable {ι : Type} [DecidableEq ι] (i : ι) {M : AlgebraData}
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))

def domainPoint (M : AlgebraData) (x : Ω) : domainBase M →⋆ₐ[ℂ] M where
  toFun a := domainEval a x
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem domain_point_ext {a b : domainBase M} (h : ∀ x, domainPoint M x a = domainPoint M x b) :
    a = b := ContinuousMap.ext h

def domainBit (M : AlgebraData) (b : Bool) : domainBase M :=
  (⟨fun x => if x 1 = b then 1 else 0,
    (continuous_of_discreteTopology (f := fun j : Bool => if j = b then (1 : M) else 0)).comp
      (continuous_apply 1)⟩ : C(Ω,M.carrier))

theorem domain_bit_shift (g : FreeGroup ι) (b : Bool) (x : Ω) :
    domainPoint M x (domainShift i α g (domainBit M b)) =
      if domainCoordinate i g x = b then 1 else 0 := by
  change α g (if x ((domainMap i g⁻¹)⁻¹ * 1) = b then 1 else 0) = _
  simp only [map_inv,inv_inv,mul_one,domainCoordinate,apply_ite (α g),map_one,map_zero]
  rfl

def domainBits : OrbitPartition (domainShift i α) Bool where
  atom := domainBit M
  total := by
    apply domain_point_ext
    intro x
    rw [map_sum,map_one]
    change ∑ b : Bool, (if x 1 = b then (1 : M) else 0) = 1
    simp
  adj := by
    intro b
    apply domain_point_ext
    intro x
    rw [map_star]
    change star (if x 1 = b then (1 : M) else 0) = _
    by_cases h : x 1 = b <;> simp [domainPoint,domainBit,domainEval,h]
  ortho := by
    intro b c
    apply domain_point_ext
    intro x
    rw [map_mul,apply_ite (domainPoint M x),map_zero]
    change (if x 1 = b then (1 : M) else 0) * (if x 1 = c then 1 else 0) =
      if b = c then (if x 1 = c then 1 else 0) else 0
    by_cases h : x 1 = b <;> by_cases k : x 1 = c <;> simp_all <;> grind
  compatible := by
    intro g h b c
    apply domain_point_ext
    intro x
    rw [map_mul,map_mul,domain_bit_shift,domain_bit_shift]
    split <;> simp

theorem domain_orbit_eval (A : Finset (FreeGroup ι)) (w : Config A Bool) (x : Ω) :
    domainPoint M x (orbitWord (domainShift i α) (domainBits i α) A w) =
      (wordEvent (domainCoordinate i) A w).indicator (fun _ => (1 : M)) x := by
  classical
  unfold orbitWord tensorWord
  rw [Finset.map_noncommProd]
  by_cases hx : x ∈ wordEvent (domainCoordinate i) A w
  · rw [Set.indicator_of_mem hx,Finset.noncommProd_eq_pow_card _ _ _ (1 : M),one_pow]
    intro g hg
    rw [wordEntry,dif_pos hg]
    exact (domain_bit_shift i α g (w ⟨g,hg⟩) x).trans (if_pos (hx ⟨g,hg⟩))
  rw [Set.indicator_of_notMem hx]
  obtain ⟨g,hg⟩ := not_forall.mp hx
  rw [← Finset.mul_noncommProd_erase A g.property,wordEntry,dif_pos g.property]
  have he := (domain_bit_shift i α g (w g) x).trans (if_neg hg)
  exact (congrArg (· * _) he).trans (zero_mul _)

theorem domain_orbit_central (A : Finset (FreeGroup ι)) (w : Config A Bool) (a : domainBase M) :
    orbitWord (domainShift i α) (domainBits i α) A w * a =
      a * orbitWord (domainShift i α) (domainBits i α) A w := by
  apply domain_point_ext
  intro x
  rw [map_mul,map_mul,domain_orbit_eval]
  by_cases h : x ∈ wordEvent (domainCoordinate i) A w <;> simp [h]

theorem domain_orbit_integral (τ : M →L[ℂ] ℂ)
    (A : Finset (FreeGroup ι)) (w : Config A Bool) (a : M) :
    domainIntegral τ (domainConst M a * orbitWord (domainShift i α) (domainBits i α) A w) =
      τ a * (domainLaw.real (wordEvent (domainCoordinate i) A w) : ℂ) := by
  have hm : MeasurableSet (wordEvent (domainCoordinate i) A w) :=
    by
      unfold wordEvent
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun g => (show Measurable (domainCoordinate i g) from measurable_pi_apply _) (measurableSet_singleton (w g))
  let s := wordEvent (domainCoordinate i) A w
  trans ∫ x, s.indicator (fun _ => τ a) x ∂domainLaw
  · apply integral_congr_ae
    filter_upwards with x
    change τ (domainPoint M x (_ * _)) = _
    rw [map_mul,domain_orbit_eval]
    change τ (a * s.indicator (fun _ => (1 : M)) x) = _
    by_cases h : x ∈ s <;> simp [h]
  rw [integral_indicator hm,setIntegral_const]
  simp [mul_comm]
end
end Entropy
