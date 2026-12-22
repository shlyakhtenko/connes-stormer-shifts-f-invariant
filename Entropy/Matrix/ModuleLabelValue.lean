import Entropy.Matrix.ModuleLabelAraki
namespace Entropy
open ClosedSubmodule Real Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : VonNeumannAlgebra H) (Ω : H)
  (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ)
  (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
  (hn : ∀ z ∈ A.commutant, T ((vectorOrbit A Ω).starProjection * z) = (vecForm Ω z).re)
  {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))

include hτ hn in
theorem module_label_araki (hp : partitionAlgebra P ≤ A.commutant) (i : K) :
    let e := (vectorOrbit A Ω).starProjection
    let a := moduleLabelDensity P e i
    let p := T a
    let v := (√p)⁻¹ • (projectionAtom P i Ω)
    p = ‖projectionAtom P i Ω‖^2 ∧ (p ≠ 0 → ‖v‖ = 1) ∧
    HasArakiValue A v (vectorPositive A Ω) (cornerDivergence T (p⁻¹ • a)) := by
  intro e a p v
  let q := projectionAtom P i
  have hq : q ∈ A.commutant := hp (partition_mem P i)
  have hqs : star q = q := projection_adjoint P i
  have hqq : q*q = q := (projection_ortho P i i).trans (if_pos rfl)
  have he : e ∈ A.commutant := orbit_other_mem A Ω
  have hes : star e = e := (isSelfAdjoint_starProjection _).star_eq
  have hee : e * e = e := ContinuousLinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)
  have heΩ : e Ω = Ω := Submodule.starProjection_eq_self_iff.mpr (orbit_self Ω A)
  have hmass : p = ‖q Ω‖^2 := by
    change T (e*q*e) = _
    rw [mul_assoc,hn _ (A.commutant.mul_mem hq he)]
    change (⟪Ω,q (e Ω)⟫_ℂ).re = _
    rw [heΩ,norm_sq_eq_re_inner (𝕜 := ℂ),← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,hqs,← ContinuousLinearMap.mul_apply,hqq]
    rfl
  refine ⟨hmass,?_,?_⟩
  · intro h
    change ‖(√p)⁻¹ • q Ω‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hmass,Real.sqrt_sq (norm_nonneg _)]
    exact inv_mul_cancel₀ (fun hz => h (by rw [hmass,hz]; norm_num))
  let r := (√p)⁻¹
  let D := r • (q*e)
  have hd : D ∈ A.commutant := by
    unfold D
    rw [← Complex.coe_smul]
    exact A.commutant.toStarSubalgebra.smul_mem (A.commutant.mul_mem hq he) _
  have hd' : star D = r • (e*q) := by simp [D,star_mul,hes,hqs]
  have hde : e * star D = star D := by rw [hd',mul_smul_comm,← mul_assoc,hee]
  have hr : r*r = p⁻¹ := by
    rw [← sq,show r = (√p)⁻¹ from rfl,inv_pow,Real.sq_sqrt (by rw [hmass]; positivity)]
  have heq : star D * D = p⁻¹ • a := by
    rw [hd']
    change (r • (e*q)) * (r • (q*e)) = p⁻¹ • (e*q*e)
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,hr,← mul_assoc,mul_assoc e q q,hqq]
  have hv : D Ω = v := by
    change r • q (e Ω) = r • q Ω
    rw [heΩ]
  have ht := module_corner_araki A Ω T hτ hn D hd hde
  rwa [hv,heq] at ht

/-- The classical conditional entropy, specified solely by the label vectors
and Araki relative entropy against the marginal vector state. -/
def HasLabelEntropy (d : ℝ) : Prop :=
  let p := fun i => ‖projectionAtom P i Ω‖^2
  ∃ D : K → ℝ, (∀ i, p i ≠ 0 → HasArakiValue A
    ((√(p i))⁻¹ • projectionAtom P i Ω) (vectorPositive A Ω) (D i)) ∧
    d = spectralSum p - ∑ i, p i * D i

include hτ hn in
theorem module_label_value_iff (hp : partitionAlgebra P ≤ A.commutant) (d : ℝ) :
    HasLabelEntropy A Ω P d ↔ d = moduleConditionalLabels P T (vectorOrbit A Ω).starProjection := by
  let e := (vectorOrbit A Ω).starProjection
  let p := fun i => T (moduleLabelDensity P e i)
  let B := fun i => cornerDivergence T ((p i)⁻¹ • moduleLabelDensity P e i)
  have he : (fun i => ‖projectionAtom P i Ω‖^2) = p :=
    funext fun i => (module_label_araki A Ω T hτ hn P hp i).1.symm
  have hb (i) : HasArakiValue A ((√(p i))⁻¹ • projectionAtom P i Ω)
      (vectorPositive A Ω) (B i) := (module_label_araki A Ω T hτ hn P hp i).2.2
  unfold HasLabelEntropy
  rw [he]
  constructor
  · rintro ⟨D,hD,hd⟩
    rw [hd]
    change spectralSum p - ∑ i, p i * D i = spectralSum p - ∑ i, p i * B i
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p i = 0
    · rw [h,zero_mul,zero_mul]
    rw [show D i = B i from tendsto_nhds_unique (hD i h) (hb i)]
  intro hd
  exact ⟨B,fun i _ => hb i,hd⟩

/-- A.2 with the conditional entropy specified by normalized vector branches. -/
theorem module_dimension_araki {ι : Type} [DecidableEq ι] [Fintype ι]
    (hr : 1 ≤ Fintype.card ι)
    {I : Finset (FreeGroup ι) → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (Q : ∀ j, LabelPartition (I j) (operatorData H))
    (C : VonNeumannAlgebra H)
    (hm : Monotone (fun j => partitionAlgebra (Q j)))
    (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C)
    (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ) (t : ℝ) (U : FreeGroup ι →* (H ≃ₗᵢ[ℂ] H))
    (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
    (hn : ∀ z ∈ A.commutant, T ((vectorOrbit A Ω).starProjection * z) = (vecForm Ω z).re)
    (m : ModuleLabelTrace A.commutant C T (vectorOrbit A Ω).starProjection t U) :
    ∃ d, (∀ j, HasLabelEntropy A Ω (Q j) (d j)) ∧
      (∀ d', (∀ j, HasLabelEntropy A Ω (Q j) (d' j)) → d' = d) ∧
      Tendsto d atTop (𝓝 (log t)) ∧
      f d = (((1 - (Fintype.card ι : ℝ))*log t : ℝ) : EReal) := by
  have hp (j) : partitionAlgebra (Q j) ≤ A.commutant := by
    apply le_trans _ m.sub
    rw [← hs]
    exact le_sSup (Set.mem_range_self j)
  obtain ⟨hl,hf,_⟩ := module_dimension_labels A Ω hr Q C hm hs T t U hτ hn m
  exact ⟨_,fun j => (module_label_value_iff A Ω T hτ hn (Q j) (hp j) _).mpr rfl,
    fun d' hd => funext fun j => (module_label_value_iff A Ω T hτ hn (Q j) (hp j) _).mp (hd j),
    hl,hf⟩
end
end Entropy
