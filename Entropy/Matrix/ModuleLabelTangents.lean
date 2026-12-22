import Entropy.Matrix.ModuleLabelEntropy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
namespace Entropy
open Real Set Topology
noncomputable section
def labelTangent (t x : ℝ) := t⁻¹ + (log t - 1)*x

theorem module_tangent_cover {x ε : ℝ} (hx : 0 ≤ x) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ labelTangent t x < negMulLog x + ε := by
  rcases hx.eq_or_lt with hz|hz
  · subst x
    refine ⟨(ε/2)⁻¹,by positivity,?_⟩
    simp [labelTangent]; linarith
  refine ⟨x⁻¹,by positivity,?_⟩
  rw [labelTangent,inv_inv,log_inv,negMulLog]
  linarith

theorem module_tangent_partition (s : Set ℝ) [CompactSpace s]
    (hs : ∀ x ∈ s, 0 ≤ x) (ε : ℝ) (he : 0 < ε) :
    ∃ (F : Finset s) (r : s → ℝ) (p : s → C(s,ℝ)), (∀ i, 0 < r i) ∧
      (∀ i, 0 ≤ p i) ∧ (∑ i ∈ F, p i) = 1 ∧
      ∀ i (x : s), labelTangent (r i) x * p i x ≤ (negMulLog x + ε) * p i x := by
  classical
  choose r hr h using fun x : s => module_tangent_cover (hs x x.property) he
  let f : s → C(s,ℝ) := fun i => ⟨fun x => max 0 (negMulLog x + ε - labelTangent (r i) x),
    by unfold labelTangent; fun_prop⟩
  let V := fun i => {x : s | 0 < f i x}
  have hV : ∀ i, IsOpen (V i) := fun i => isOpen_lt continuous_const (f i).continuous
  have hu : univ ⊆ ⋃ i, V i := by
    intro x _
    exact mem_iUnion.mpr ⟨x,lt_max_of_lt_right (sub_pos.mpr (h x))⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover V hV hu
  let w := ∑ i ∈ F, f i
  have hw (x : s) : 0 < w x := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    simp only [w,ContinuousMap.sum_apply]
    exact Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨i,hi,hx⟩
  let p : s → C(s,ℝ) := fun i => ⟨fun x => f i x / w x,
    (f i).continuous.div w.continuous (fun x => (hw x).ne')⟩
  have hp (i : s) (x : s) : 0 ≤ p i x :=
    div_nonneg (le_max_left _ _) (hw x).le
  refine ⟨F,r,p,hr,hp,?_,?_⟩
  · ext x
    simp only [ContinuousMap.sum_apply,ContinuousMap.one_apply,p,ContinuousMap.coe_mk,← Finset.sum_div]
    simpa only [w,ContinuousMap.sum_apply] using div_self (hw x).ne'
  intro i x
  by_cases ht : labelTangent (r i) x ≤ negMulLog x + ε
  · exact mul_le_mul_of_nonneg_right ht (hp i x)
  have hz : f i x = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge ht))
  simp [p,hz]
end
end Entropy
