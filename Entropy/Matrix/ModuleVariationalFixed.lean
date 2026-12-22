import Entropy.Matrix.ModuleVariationalLimit
import Entropy.Matrix.ModuleVariational
namespace Entropy
open ClosedSubmodule VonNeumannAlgebra Filter Set Topology
open scoped InnerProductSpace
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 1700000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype I] [DecidableEq I] (A : VonNeumannAlgebra H) (Ω : H) (hΩ : ‖Ω‖ = 1)
  (P : LabelPartition I (operatorData H)) (ha : A ≤ (partitionAlgebra P).commutant)
  (j : H →ₗᵢ[ℂ] K) (Q : LabelPartition I (operatorData K))
  (hq : ∀ i, projectionAtom Q i (j Ω) = j (projectionAtom P i Ω))
  (M : VonNeumannAlgebra K)
  (hi : ∀ x ∈ A, ∃ y ∈ M, (∀ a, y (j a) = j (x a)) ∧ (∀ a, star y (j a) = j (star x a)))
  (he : ∀ y ∈ M, ∃ x ∈ A, ∀ a b, ⟪j a,y (j b)⟫_ℂ = ⟪a,x b⟫_ℂ)

include hq in
theorem module_lift_mass : branchMass Q (j Ω) = branchMass P Ω := by
  funext i
  simp [branchMass,hq]

include hq in
theorem module_lift_branch (i : I) : branchVector Q (j Ω) i = j (branchVector P Ω i) := by
  by_cases h : projectionAtom P i Ω = 0
  · simp [branchVector,hq,h]
  have h' : j (projectionAtom P i Ω) ≠ 0 := by
    rw [← map_zero j]
    exact j.injective.ne h
  simp [branchVector,hq,h,h']
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul]

include hΩ in
theorem module_branch_domination (i : I) (hp : branchMass P Ω i ≠ 0) :
    1 ≤ (branchMass P Ω i)⁻¹ ∧ ∀ x ∈ (partitionAlgebra P).commutant,
      ‖x (branchVector P Ω i)‖^2 ≤ (branchMass P Ω i)⁻¹ * ‖x Ω‖^2 := by
  have h : 0 < branchMass P Ω i := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp)
  have hu : branchMass P Ω i ≤ 1 := by
    simpa only [branch_unit P Ω hΩ i,hΩ,one_pow,mul_one,ContinuousLinearMap.one_apply] using
      branch_bound P Ω 1 (partitionAlgebra P).commutant.one_mem i
  exact ⟨(one_le_inv₀ h).mpr hu,fun x hx => (le_inv_mul_iff₀ h).mpr (branch_bound P Ω x hx i)⟩

include hΩ ha hq hi he in
theorem module_lift_labels [Nontrivial K] {G : Type} [Countable G]
    (W : G → VonNeumannAlgebra K)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (hm : sitesJoin W univ = M) (hcq : M ≤ (partitionAlgebra Q).commutant)
    {d : ℝ} (hd : HasLabelEntropy A Ω P d) :
    Tendsto (fun F => partitionJoint Q (j Ω) W F - siteConditional (j Ω) W F ⊥)
      atTop (𝓝 d) := by
  classical
  let B := fun F : Finset G => sitesJoin W F
  have hb : Monotone B := fun _ _ h => sitesJoin_mono W (Finset.coe_subset.mpr h)
  have hs : sSup (range B) = M := (finite_join_sup W).trans hm
  have hv : ‖j Ω‖ = 1 := (j.norm_map Ω).trans hΩ
  have hp := module_lift_mass Ω P j Q hq
  obtain ⟨D,hD,hd'⟩ := hd
  have ht (i : I) : Tendsto (fun F => branchMass Q (j Ω) i *
      relativeIntegral (branchVector Q (j Ω) i) (B F) (vecForm (j Ω)))
      atTop (𝓝 (branchMass P Ω i * D i)) := by
    by_cases h : branchMass P Ω i = 0
    · simp [hp,h]
    obtain ⟨hl,hu⟩ := module_branch_domination Ω hΩ P i h
    obtain ⟨hl',hu'⟩ := module_branch_domination (j Ω) hv Q i (by rwa [hp])
    have h₁ := module_vector_araki _ Ω (branch_unit P Ω hΩ i) hΩ A hl (fun x hx => hu x (ha hx))
    have h₂ := hD i h
    have hz : projectionAtom P i Ω ≠ 0 := fun e => h (by simp [branchMass,e])
    rw [branchVector,if_neg hz] at h₁
    simp only [Real.sqrt_sq (norm_nonneg _)] at h₂
    have eq := tendsto_nhds_unique h₂ h₁
    have hlm := module_vector_limit _ _ (branch_unit Q (j Ω) hv i) hv M hl'
      (fun x hx => hu' x (hcq hx)) B hb hs
    have hh := hlm.const_mul (branchMass Q (j Ω) i)
    suffices D i = relativeIntegral (branchVector Q (j Ω) i) M (vecForm (j Ω)) by
      rw [this,← hp]
      exact hh
    rw [module_lift_branch Ω P j Q hq,module_vector_compression _ _ A j M hi he,
      eq,branchVector,if_neg hz]
  have hlim := tendsto_const_nhds (x := spectralSum (branchMass P Ω)) |>.sub
    (tendsto_finsetSum Finset.univ (fun i _ => ht i))
  rw [hd']
  refine hlim.congr (fun F => ?_)
  dsimp only
  rw [branch_information Q (j Ω) hv (B F) (finite_sites_factor W hw hc F)
    ((sitesJoin_mono W (subset_univ _)).trans (hm.le.trans hcq))]
  unfold partitionJoint siteConditional B
  rw [hp]
  ring
end
end Entropy
