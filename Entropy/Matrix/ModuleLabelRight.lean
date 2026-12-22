import Entropy.Matrix.ModuleLabelDimension
import Entropy.Matrix.Multiplicity
import Entropy.Matrix.CommonOrbit
import Entropy.Matrix.EigenBound
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : VonNeumannAlgebra H) (Ω : H)

theorem module_label_right_action
    (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
    (x : H →L[ℂ] H) (hx : x ∈ A) :
    ∃ y ∈ A.commutant, y Ω = x Ω := by
  let S := vectorOrbit A Ω
  let u : A.toStarSubalgebra →ₗ[ℂ] S :=
    { toFun := orbitVector A Ω
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : A.toStarSubalgebra →ₗ[ℂ] H :=
    { toFun := fun a => a.val (x Ω)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h (z : H →L[ℂ] H) (hz : z ∈ A) : stateEigen A Ω 1 z :=
    ⟨hz,fun b hb => by simpa using hτ z hz b hb⟩
  have hb (a : A.toStarSubalgebra) : ‖f a‖ ≤ ‖x‖ * ‖u a‖ := by
    have hl := eigen_right_bound A Ω zero_lt_one zero_lt_one (h _ a.property) (h x hx)
    rw [Real.sqrt_one,div_one] at hl
    exact hl
  let V := f.extendOfNorm u
  let y := V.comp S.orthogonalProjection
  have hy (a : A.toStarSubalgebra) : y (a.val Ω) = a.val (x Ω) := by
    change V (S.orthogonalProjection (u a).val) = f a
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq (f := f) (e := u) (orbitVector_dense A Ω) ⟨_,hb⟩ a
  refine ⟨y,mem_commutant_iff.mpr ?_,hy 1⟩
  intro b hb'
  have he : y * S.starProjection = y := by
    ext w
    change V (S.orthogonalProjection (S.orthogonalProjection w).val) = _
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
    rfl
  have hc : b * S.starProjection = S.starProjection * b :=
    mem_commutant_iff.mp (orbit_other_mem A Ω) b hb'
  have hh (w : S) : (b*y) w.val = (y*b) w.val := by
    refine (orbitVector_dense A Ω).induction_on (p := fun w => (b*y) w.val = (y*b) w.val) w ?_ ?_
    · exact isClosed_eq ((b*y).continuous.comp continuous_subtype_val)
        ((y*b).continuous.comp continuous_subtype_val)
    intro a
    change b (y (a.val Ω)) = y ((b*a.val) Ω)
    rw [hy]
    exact (hy ⟨_,A.mul_mem hb' a.property⟩).symm
  apply ContinuousLinearMap.ext
  intro w
  have hw : (b*y*S.starProjection) w = (y*b*S.starProjection) w :=
    hh (S.orthogonalProjection w)
  rwa [mul_assoc,he,mul_assoc,hc,← mul_assoc,he] at hw

theorem module_label_density_representation (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ)
    (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
    (hn : ∀ z ∈ A.commutant, T ((vectorOrbit A Ω).starProjection * z) = (vecForm Ω z).re)
    {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))
    (hp : partitionAlgebra P ≤ A.commutant) (x : H →L[ℂ] H) (hx : x ∈ A) :
    let e := (vectorOrbit A Ω).starProjection
    ∃ y ∈ A.commutant, y Ω = x Ω ∧ ∀ i,
      T (moduleLabelDensity P e i * y) = (vecForm Ω (x * projectionAtom P i)).re := by
  intro e
  obtain ⟨y,hy,he⟩ := module_label_right_action A Ω hτ x hx
  refine ⟨y,hy,he,fun i => ?_⟩
  have hq := hp (partition_mem P i)
  have hv : e (x Ω) = x Ω :=
    Submodule.starProjection_eq_self_iff.mpr (orbit_invariant Ω hx (orbit_self Ω A))
  unfold moduleLabelDensity
  rw [mul_assoc,mul_assoc,hn _ (A.commutant.mul_mem hq
    (A.commutant.mul_mem (orbit_other_mem A Ω) hy)),mem_commutant_iff.mp hq x hx]
  change (⟪Ω,projectionAtom P i (e (y Ω))⟫_ℂ).re = (⟪Ω,projectionAtom P i (x Ω)⟫_ℂ).re
  rw [he,hv]

/-- Lemma A.2 in the joint cyclic representation, with the module trace
normalized on the standard corner. The last clause identifies the
densities against every left observable. -/
theorem module_dimension_labels {ι : Type} [DecidableEq ι] [Fintype ι]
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
    let e := (vectorOrbit A Ω).starProjection
    let d := fun j => moduleConditionalLabels (Q j) T e
    Filter.Tendsto d Filter.atTop (nhds (Real.log t)) ∧
    f d = (((1 - (Fintype.card ι : ℝ))*Real.log t : ℝ) : EReal) ∧
    ∀ j, ∀ x ∈ A, ∃ y ∈ A.commutant, y Ω = x Ω ∧ ∀ i,
      T (moduleLabelDensity (Q j) e i * y) = (vecForm Ω (x * projectionAtom (Q j) i)).re := by
  obtain ⟨hl,hf⟩ := module_label_dimension m hr Q hm hs
  refine ⟨hl,hf,fun j x hx => ?_⟩
  have hq : partitionAlgebra (Q j) ≤ C := by rw [← hs]; exact le_sSup (Set.mem_range_self j)
  exact module_label_density_representation A Ω T hτ hn (Q j) (hq.trans m.sub) x hx
end
end Entropy
