import Entropy.Matrix.CenterPair
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder Classical
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (a : H →L[ℂ] H)

theorem kernel_projection_mem (ha : a ∈ N) : (a.ker).starProjection ∈ N := by
  rw [← commutant_commutant N,mem_commutant_iff]
  have hi (b : H →L[ℂ] H) (hb : b ∈ N.commutant) (w : H) (hw : w ∈ a.ker) :
      b w ∈ a.ker :=
    (show a (b w) = 0 from
      (congrArg (fun t : H →L[ℂ] H => t w) (mem_commutant_iff.mp hb a ha)).trans
        ((congrArg b (show a w = 0 from hw)).trans (map_zero b)))
  intro b hb
  ext w
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hi b hb _ (Submodule.starProjection_apply_mem _ w)
  intro z hz
  change ⟪b w - b (a.ker.starProjection w),z⟫_ℂ = 0
  rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero _ _ (hi _ (N.commutant.toStarSubalgebra.star_mem' hb) z hz)

theorem positive_part_mem (ha : a ∈ N) : a⁺ ∈ N :=
  (commutant_commutant N).le (mem_commutant_iff.mpr (fun b hb =>
    ((show Commute a b from mem_commutant_iff.mp hb a ha).cfcₙ_real (·⁺)).symm.eq))

theorem sign_cut (ha : a ∈ N) (hs : IsSelfAdjoint a) :
    ∃ p ∈ N, IsStarProjection p ∧ (1 - (p+p)) * CFC.abs a = a := by
  let p := (a⁺).ker.starProjection
  have hp : IsStarProjection p :=
    ⟨(a⁺).ker.isIdempotentElem_starProjection, isSelfAdjoint_starProjection _⟩
  have hz : a⁺ * p = 0 := ContinuousLinearMap.ext fun x =>
    (show p x ∈ (a⁺).ker from Submodule.starProjection_apply_mem _ x)
  have hl : p * a⁺ = 0 := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg a)).star_eq,star_zero] using congrArg star hz
  have hr : p * a⁻ = a⁻ := ContinuousLinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.mpr
      (show a⁺ (a⁻ x) = 0 from congrArg (fun t : H →L[ℂ] H => t x) (CFC.posPart_mul_negPart a))
  refine ⟨p,kernel_projection_mem N _ (positive_part_mem N a ha),hp,?_⟩
  rw [← CFC.posPart_add_negPart a hs,sub_mul,one_mul,add_mul,mul_add,hl,hr,zero_add,
    ← sub_sub,add_sub_cancel_right,CFC.posPart_sub_negPart a hs]

theorem centered_norm [Nontrivial H] :
    ‖CFC.abs a + CFC.abs a - ‖a‖ • (1 : H →L[ℂ] H)‖ ≤ ‖a‖ := by
  have he : IsSelfAdjoint (CFC.abs a) := IsSelfAdjoint.of_nonneg (CFC.abs_nonneg a)
  have h := (norm_cfc_le_iff (fun x : ℝ => x + x - ‖a‖) (CFC.abs a) (norm_nonneg a)).mpr
    (fun x hx => by
      have hu := spectrum.norm_le_norm_of_mem hx
      have hl := spectrum_nonneg_of_nonneg (CFC.abs_nonneg a) hx
      rw [CFC.norm_abs,Real.norm_eq_abs,abs_of_nonneg hl] at hu
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith)
  rw [cfc_sub (fun x : ℝ => x+x) (fun _ => ‖a‖),cfc_const _ _ he,
    cfc_add (CFC.abs a) (fun x : ℝ => x) (fun x : ℝ => x),cfc_id' ℝ _ he,Algebra.algebraMap_eq_smul_one] at h
  exact h

end
end Entropy
