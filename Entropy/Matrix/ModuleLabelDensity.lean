import Entropy.Matrix.ModuleLabelCompression
namespace Entropy
open VonNeumannAlgebra Filter Set Topology Real Finset
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] {N C : VonNeumannAlgebra H}
  {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {e : H →L[ℂ] H} {t : ℝ}
  {U : G →* (H ≃ₗᵢ[ℂ] H)} (m : ModuleLabelTrace N C T e t U)
  {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))

def moduleLabelDensity (e : H →L[ℂ] H) (i : K) := e * projectionAtom P i * e

/-- Relative entropy against the normalized trace in the standard corner. -/
def cornerDivergence (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ) (ρ : H →L[ℂ] H) :=
  -T (cfc negMulLog ρ)

def moduleConditionalLabels (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ) (e : H →L[ℂ] H) :=
  let a := moduleLabelDensity P e
  let p := fun i => T (a i)
  spectralSum p - ∑ i, p i * cornerDivergence T ((p i)⁻¹ • a i)

theorem module_eta_scale (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) (r : ℝ) :
    cfc negMulLog (r • a) = negMulLog r • a + r • cfc negMulLog a := by
  rw [← cfc_comp_const_mul r negMulLog a continuous_negMulLog.continuousOn ha]
  have he : (fun x : ℝ => negMulLog (r*x)) =
      fun x => negMulLog r*x + r*negMulLog x := by
    funext x
    rw [negMulLog_mul,mul_comm x]
  rw [he,cfc_add a (fun x => negMulLog r*x) (fun x => r*negMulLog x),
    cfc_const_mul_id _ a ha,cfc_const_mul _ _ _ continuous_negMulLog.continuousOn]

include m in
theorem module_label_density (hp : partitionAlgebra P ≤ N) (i : K) :
    let a := moduleLabelDensity P e i
    let p := T a
    0 ≤ p ∧ (p = 0 → a = 0) ∧ (p ≠ 0 → T (p⁻¹ • a) = 1) ∧
    negMulLog p - p * cornerDivergence T (p⁻¹ • a) = T (cfc negMulLog a) := by
  intro a p
  have hes : star e = e := by
    have h := (congrArg star m.proj).symm
    rw [star_mul,star_star,m.proj] at h
    exact h
  let y := e * projectionAtom P i
  have he : y * star y = a := by
    unfold y a moduleLabelDensity
    rw [star_mul,projection_adjoint,hes,← mul_assoc,mul_assoc e,projection_ortho,if_pos rfl]
  have ha : 0 ≤ a := he ▸ mul_star_self_nonneg y
  have hz (h : p = 0) : a = 0 := by
    have hy : y = 0 := m.faithful _ (N.mul_mem m.mem (hp (partition_mem P i))) (he ▸ h : T (y*star y) = 0)
    rw [← he,hy,zero_mul]
  have hpos : 0 ≤ p := (map_zero T).symm.le.trans (m.mono ha)
  refine ⟨hpos,hz,fun h => ?_,?_⟩
  · rw [map_smul,smul_eq_mul,show T a = p from rfl,inv_mul_cancel₀ h]
  by_cases h : p = 0
  · rw [hz h,h]; simp [cornerDivergence]
  unfold cornerDivergence
  rw [module_eta_scale a ha.isSelfAdjoint,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      show T a = p from rfl]
  have hh := negMulLog_mul p p⁻¹
  rw [mul_inv_cancel₀ h,negMulLog_one] at hh
  rw [mul_neg,mul_add,← mul_assoc,← mul_assoc p p⁻¹,mul_inv_cancel₀ h,one_mul]
  have hk := congrArg (fun x : ℝ => p*x) hh
  dsimp only at hk
  rw [mul_zero,mul_add,← mul_assoc p p⁻¹,mul_inv_cancel₀ h,one_mul] at hk
  linarith

include m in
theorem module_label_conditional (hp : partitionAlgebra P ≤ N) :
    moduleConditionalLabels P T e = compressedLabels T e P := by
  unfold moduleConditionalLabels spectralSum compressedLabels
  dsimp only
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (module_label_density m P hp i).2.2.2

include m in
theorem module_conditional_limit {J : Type} [Preorder J]
    {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (Q : ∀ j, LabelPartition (I j) (operatorData H))
    (hm : Monotone (fun j => partitionAlgebra (Q j)))
    (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C) :
    Tendsto (fun j => moduleConditionalLabels (Q j) T e) atTop (𝓝 (log t)) := by
  apply (compressed_labels_limit m Q hm hs).congr
  intro j
  exact (module_label_conditional m (Q j)
    (le_trans (le_sSup (mem_range_self j)) (hs.symm ▸ m.sub))).symm
include m in
theorem module_label_probabilities (hp : partitionAlgebra P ≤ N) :
    (∀ i, 0 ≤ T (moduleLabelDensity P e i)) ∧
    ∑ i, T (moduleLabelDensity P e i) = 1 := by
  refine ⟨fun i => (module_label_density m P hp i).1,?_⟩
  have hes : star e = e := by
    have h := (congrArg star m.proj).symm
    rw [star_mul,star_star,m.proj] at h
    exact h
  have hee : e*e = e := by simpa only [hes] using m.proj
  unfold moduleLabelDensity
  rw [← map_sum,← sum_mul,← mul_sum,projection_total,mul_one,hee]
  simpa using m.standard 1

include m in
theorem module_dimension_from_joint {ι : Type} [DecidableEq ι] [Fintype ι]
    {I : Finset (FreeGroup ι) → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (Q : ∀ j, LabelPartition (I j) (operatorData H))
    (hm : Monotone (fun j => partitionAlgebra (Q j)))
    (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C)
    (L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ) (hl : Submodular L)
    (hi : ∀ g A, L (A.map (simultaneous g).toEmbedding) = L A)
    (hd : Conditional (pairEval L) (fun j => moduleConditionalLabels (Q j) T e)) :
    let d := fun j => moduleConditionalLabels (Q j) T e
    Tendsto d atTop (𝓝 (log t)) ∧
      f d = (((1 - (Fintype.card ι : ℝ))*log t : ℝ) : EReal) := by
  obtain ⟨_,ds,di⟩ := conditional_law (pair_law hl hi) hd
  have ht := module_conditional_limit m Q hm hs
  exact ⟨ht,module_label_rate ds di ht⟩
end
end Entropy
