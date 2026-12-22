import Entropy.Matrix.EigenAverage
import Entropy.Matrix.PredualCluster
import Entropy.Matrix.NormalAction
namespace Entropy
open VonNeumannAlgebra Filter Set Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N C : VonNeumannAlgebra H)
  (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ)
  (htr : ∀ x ∈ N, ∀ y ∈ N, T (x*y) = T (y*x))
  {J : Type} [Preorder J]
  {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (Q : ∀ j, LabelPartition (I j) (operatorData H))
  (hm : Monotone (fun j => partitionAlgebra (Q j)))
  (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C)
  (hc : C ≤ N) (hab : C ≤ C.commutant)
  (hma : ∀ x ∈ N, x ∈ C.commutant → x ∈ C)
  (e : H →L[ℂ] H) (he : e ∈ N)

include htr in
theorem module_pinch_test {K : Type} [Fintype K] [DecidableEq K]
    (P : LabelPartition K (operatorData H)) (hp : partitionAlgebra P ≤ N)
    (x y : H →L[ℂ] H) (hx : x ∈ N) (hy : y ∈ N) (hc' : y ∈ (partitionAlgebra P).commutant) :
    T (operatorPinch P x * y) = T (x*y) := by
  conv_rhs => rw [← pinch_fixed P y hc']
  rw [operatorPinch,operatorPinch,Finset.sum_mul,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := hp (partition_mem P i)
  simp only [mul_assoc]
  rw [htr _ hi _ (N.mul_mem hx (N.mul_mem hi hy))]
  simp only [mul_assoc]

def moduleTraceNormal : Prop :=
  ∀ b ∈ N, ∃ w : vectorSpacePredual N, ∀ a : N.toStarSubalgebra,
    T (a.val*b) = ((concretePredual N).symm a w).re

include hm hs hc hab hma he htr in
theorem module_label_cluster (hn : moduleTraceNormal N T)
    (F : Ultrafilter J) (hf : (F : Filter J) ≤ atTop) :
    ∃ z ∈ C, (∀ b ∈ C, T (z*b) = T (e*b)) ∧
      Tendsto (fun j => T (operatorPinch (Q j) e * operatorPinch (Q j) e))
        (F : Filter J) (𝓝 (T (z*e))) := by
  have hl (j : J) : partitionAlgebra (Q j) ≤ C := by
    rw [← hs]
    exact le_sSup (mem_range_self j)
  have hx (j : J) : operatorPinch (Q j) e ∈ N := by
    apply N.toStarSubalgebra.sum_mem
    intro i _
    have hi := hc (hl j (partition_mem (Q j) i))
    exact N.mul_mem (N.mul_mem hi he) hi
  let X := fun j => operatorPinch (Q j) e
  let u : J → N.toStarSubalgebra := fun j => ⟨X j,hx j⟩
  have hu (j) : ‖u j‖ ≤ ‖e‖ :=
    (X j).opNorm_le_bound (norm_nonneg e) (pinch_bound (Q j) e)
  obtain ⟨a,_,ha⟩ := predual_cluster (concretePredual N) F u hu
  have hw : weakAlong F X a.val := by
    intro x y
    simpa only [Function.comp_def,inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp
        (show Tendsto (fun j => ⟪y,X j x⟫_ℂ) (F : Filter J) (𝓝 ⟪y,a.val x⟫_ℂ) from
          ha (preVector N y x))
  have hz : a.val ∈ C := by
    apply hma _ a.property
    rw [← hs]
    let L := sInf (range (fun j => (partitionAlgebra (Q j)).commutant))
    have hL : a.val ∈ L := by
      apply (vn_intersection_iff _ _).mpr
      rintro _ ⟨j,rfl⟩
      apply mem_commutant_iff.mpr
      intro y hy
      apply weak_commutes hw
      apply hf
      filter_upwards [eventually_ge_atTop j] with k hk
      exact mem_commutant_iff.mp (pinch_in_commutant (Q k) e) y (hm hk hy)
    refine (show L ≤ _ from vn_commute_flip ?_) hL
    apply sSup_le
    rintro _ ⟨j,rfl⟩
    exact vn_commute_flip (sInf_le (mem_range_self j))
  have ht (b) (hb : b ∈ N) :
      Tendsto (fun j => T (X j*b)) (F : Filter J) (𝓝 (T (a.val*b))) := by
    obtain ⟨w,hw'⟩ := hn b hb
    rw [hw' a]
    exact ((Complex.continuous_re.tendsto _).comp (ha w)).congr (fun j => (hw' (u j)).symm)
  refine ⟨a.val,hz,?_,?_⟩
  · intro b hb
    exact tendsto_nhds_unique (ht b (hc hb)) (tendsto_const_nhds.congr fun j =>
      (module_pinch_test N T htr (Q j) ((hl j).trans hc) e b he (hc hb)
        (vn_commute_mono (hl j) (hab hb))).symm)
  apply (ht e he).congr
  intro j
  exact (htr _ (hx j) _ he).trans
    (module_pinch_test N T htr (Q j) ((hl j).trans hc) e _ he (hx j)
      (pinch_in_commutant (Q j) e)).symm
end
end Entropy
