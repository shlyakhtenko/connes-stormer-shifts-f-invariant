import Entropy.Matrix.DirectedCost
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

open Filter MeasureTheory Set Topology
variable (v : H) (D : Set (VonNeumannAlgebra H)) (hn : D.Nonempty) (hd : DirectedOn (· ≤ ·) D)

def rationalTest (p : ℚ × ℚ) (B : VonNeumannAlgebra H) : Prop :=
  0 ≤ (p.1 : ℝ) ∧ siteInf f v B p.1 < p.2

theorem test_up {B L : VonNeumannAlgebra H} (h : B ≤ L) (p : ℚ × ℚ)
    (hp : rationalTest f v p B) : rationalTest f v p L :=
  ⟨hp.1,(site_inf_anti f v B hp.1 h).trans_lt hp.2⟩

include hn hd in
theorem finite_tests (S : Finset (ℚ × ℚ)) :
    ∃ B ∈ D, ∀ p ∈ S, rationalTest f v p (sSup D) → rationalTest f v p B := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨B,hb⟩ := hn
    exact ⟨B,hb,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨B,hb,hB⟩ := ih
    have he : ∃ C ∈ D, rationalTest f v p (sSup D) → rationalTest f v p C := by
      by_cases ht : rationalTest f v p (sSup D)
      · obtain ⟨_,⟨C,hc,rfl⟩,_,hC⟩ := (directed_inf f v _ ht.1 D hn hd).exists_between ht.2
        exact ⟨C,hc,fun _ => ⟨ht.1,hC⟩⟩
      exact ⟨B,hb,fun h => (ht h).elim⟩
    obtain ⟨C,hc,hC⟩ := he
    obtain ⟨L,hl,h₁,h₂⟩ := hd B hb C hc
    refine ⟨L,hl,fun q hq h => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact test_up f v h₂ _ (hC h)
    · exact test_up f v h₁ _ (hB q hq h)

theorem test_above (B : VonNeumannAlgebra H) {t r : ℝ} (ht : 0 ≤ t)
    (hr : siteInf f v B t < r) :
    ∃ p : ℚ × ℚ, rationalTest f v p B ∧ t ≤ p.1 ∧ (p.2 : ℝ) < r := by
  obtain ⟨b,hb,hbr⟩ := exists_rat_btwn hr
  have he : ∃ x ∈ B, siteCost f v t x < b := by
    by_contra! h
    exact hb.not_ge (le_site_inf f v B h)
  obtain ⟨x,hx,h⟩ := he
  let e := traceEnergy f v (star x)
  have hd : 0 < e+1 := add_pos_of_nonneg_of_pos (trace_energy_nonneg f v _) zero_lt_one
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn
    (lt_add_of_pos_right t (div_pos (sub_pos.mpr h) hd))
  have hp := ht.trans ha.le
  refine ⟨(a,b),⟨hp,(site_inf_le f v B hp x hx).trans_lt ?_⟩,ha.le,hbr⟩
  have hi := (lt_div_iff₀ hd).mp (sub_lt_iff_lt_add'.mpr ha')
  change ‖v - x v‖ ^ 2 + (a:ℝ)*e < (b:ℝ)
  change ((a:ℝ)-t)*(e+1) < (b:ℝ) - (‖v - x v‖ ^ 2 + t*e) at hi
  linarith

include hn hd in
theorem sample_inf :
    ∃ F : Finset (ℚ × ℚ) → VonNeumannAlgebra H, (∀ S, F S ∈ D) ∧
      ∀ t : ℝ, 0 ≤ t → Tendsto (fun S => siteInf f v (F S) t) atTop
        (𝓝 (siteInf f v (sSup D) t)) := by
  choose F hF hS using finite_tests f v D hn hd
  refine ⟨F,hF,fun t ht => tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩⟩
  · exact Eventually.of_forall fun S =>
      hr.trans_le (site_inf_anti f v _ ht (le_sSup (hF S)))
  · obtain ⟨p,hp,htp,hpr⟩ := test_above f v _ ht hr
    filter_upwards [eventually_ge_atTop ({p} : Finset (ℚ × ℚ))] with S h
    have he := (hS S p (h (Finset.mem_singleton_self p)) hp).2
    have hi := site_inf_mono f v (F S) htp
    simp only [max_eq_left ht,max_eq_left hp.1] at hi
    exact hi.trans_lt (he.trans hpr)

end
end Entropy
