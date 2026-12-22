import Entropy.Matrix.ModuleLabelJensen
import Entropy.Tree.MonotoneRate
namespace Entropy
open VonNeumannAlgebra Filter Set Topology Real
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] {N C : VonNeumannAlgebra H}
  {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {e : H →L[ℂ] H} {t : ℝ}
  {U : G →* (H ≃ₗᵢ[ℂ] H)} (m : ModuleLabelTrace N C T e t U)
  {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
  (P : LabelPartition K (operatorData H)) (Q : LabelPartition L (operatorData H))

include m in
theorem module_label_positive (hp : partitionAlgebra P ≤ N) :
    0 ≤ operatorPinch P e ∧ operatorPinch P e ∈ N := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    have h := star_mul_self_nonneg (e * projectionAtom P i)
    rwa [star_mul,projection_adjoint,← mul_assoc,mul_assoc _ (star e),m.proj] at h
  apply N.toStarSubalgebra.sum_mem
  intro i _
  have hi := hp (partition_mem P i)
  exact N.mul_mem (N.mul_mem hi m.mem) hi

include m in
theorem module_label_refinement (hp : partitionAlgebra P ≤ partitionAlgebra Q)
    (hq : partitionAlgebra Q ≤ N) :
    moduleConditionalLabels P T e ≤ moduleConditionalLabels Q T e := by
  have hn := hp.trans hq
  rw [module_label_conditional m P hn,module_label_conditional m Q hq,
      module_label_compression m P hn,module_label_compression m Q hq]
  obtain ⟨ha,hna⟩ := module_label_positive m P hn
  obtain ⟨hb,hnb⟩ := module_label_positive m Q hq
  apply module_trace_jensen m ha hb hna hnb
  intro f
  have hx := module_cfc_mem N hnb hb.isSelfAdjoint f
  have hy := module_cfc_mem _ (pinch_in_commutant Q e) hb.isSelfAdjoint f
  exact (module_pinch_test N T m.trace P hn e _ m.mem hx (vn_commute_mono hp hy)).trans
    (module_pinch_test N T m.trace Q hq e _ m.mem hx hy).symm

include m in
theorem module_label_dimension {ι : Type} [DecidableEq ι] [Fintype ι]
    (hr : 1 ≤ Fintype.card ι)
    {I : Finset (FreeGroup ι) → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (A : ∀ j, LabelPartition (I j) (operatorData H))
    (hm : Monotone (fun j => partitionAlgebra (A j)))
    (hs : sSup (Set.range (fun j => partitionAlgebra (A j))) = C) :
    let d := fun j => moduleConditionalLabels (A j) T e
    Tendsto d atTop (𝓝 (log t)) ∧
      f d = (((1 - (Fintype.card ι : ℝ))*log t : ℝ) : EReal) := by
  intro d
  have ht := module_conditional_limit m A hm hs
  refine ⟨ht,monotone_label_rate hr ?_ ht⟩
  intro i j hij
  exact module_label_refinement m (A i) (A j) (hm hij)
    (le_trans (le_sSup (mem_range_self j)) (hs.symm ▸ m.sub))
end
end Entropy
