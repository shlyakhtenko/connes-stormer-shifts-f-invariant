import Entropy.Matrix.BranchInformation
import Entropy.Matrix.VariationalTree
import Entropy.Tree.ConditionalLimit

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
  (v : H) (hv : ‖v‖ = 1)

variable [Nontrivial H] {G : Type} (W : G → VonNeumannAlgebra H)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)

def partitionJoint (F : Finset G) :=
  spectralSum (branchMass P v) + siteConditional v W F (partitionAlgebra P)

omit [Nontrivial H] in
theorem finite_join_sup :
    sSup (range (fun F : Finset G => sitesJoin W F)) = sitesJoin W univ := by
  classical
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨F,rfl⟩
    exact sitesJoin_mono W (subset_univ _)
  apply (sitesJoin_le W).mpr
  intro i _
  have he : W i ≤ sitesJoin W (↑({i} : Finset G)) := (sitesJoin_le W).mp le_rfl i (by simp)
  exact he.trans (le_sSup (mem_range_self ({i} : Finset G)))

include hv hw hc in
theorem partition_prediction [Countable G]
    (hp : sitesJoin W univ ≤ (partitionAlgebra P).commutant)
    (hy : ∀ i, ∃ y ∈ sitesJoin W univ, y v = projectionAtom P i v ∧ star y = y) :
    Tendsto (fun F => partitionJoint P v W F - siteConditional v W F ⊥)
      atTop (𝓝 0) := by
  let A := fun F : Finset G => sitesJoin W F
  have ha : Monotone A := fun _ _ h => sitesJoin_mono W (Finset.coe_subset.mpr h)
  have h (i : K) : Tendsto (fun F => branchMass P v i *
      relativeIntegral (branchVector P v i) (A F) (vecForm v))
      atTop (𝓝 (Real.negMulLog (branchMass P v i))) := by
    obtain ⟨y,hm,he,hs⟩ := hy i
    exact branch_prediction P v hv A ha _ (finite_join_sup W) hp i y hm he hs
  have hl := tendsto_finsetSum Finset.univ (fun i _ => h i)
  have ht := tendsto_const_nhds (x := spectralSum (branchMass P v)) |>.sub hl
  rw [spectralSum,sub_self] at ht
  refine ht.congr (fun F => ?_)
  dsimp only
  rw [branch_information P v hv (A F) (finite_sites_factor W hw hc F)
    ((sitesJoin_mono W (subset_univ _)).trans hp)]
  unfold partitionJoint siteConditional spectralSum A
  ring

include hv in
theorem partition_conditioning {J : Type} [Nonempty J] [Preorder J] [IsDirectedOrder J]
    (A : VonNeumannAlgebra H) (hm : matrixFactor A)
    (N : J → VonNeumannAlgebra H) (hn : Monotone N) (L : VonNeumannAlgebra H)
    (hl : sSup (range N) = L) (ha : A ≤ L.commutant) :
    Tendsto (fun j => factorEntropy v A (N j)) atTop (𝓝 (factorEntropy v A L)) := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hm
  have hdir : DirectedOn (· ≤ ·) (range N) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
    exact ⟨_,mem_range_self k,hn hi,hn hj⟩
  have hg := directed_conditional f v (range N) (range_nonempty N) hdir hv A
  rw [hl,← range_comp] at hg
  rw [factor_entropy_eq f hf v hv ha]
  have ht := tendsto_atTop_isGLB
    (show Antitone (traceConditional f v A ∘ N) from
      fun _ _ h => trace_conditional_anti f v hv A (hn h)) hg
  refine ht.congr (fun j => ?_)
  have hj : N j ≤ L := hl ▸ le_sSup (mem_range_self j)
  exact (factor_entropy_eq f hf v hv (ha.trans (vn_commute_mono hj))).symm

end
end Entropy
