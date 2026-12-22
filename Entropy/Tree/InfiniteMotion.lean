import Entropy.Tree.LocalProjection
import Mathlib.Analysis.InnerProductSpace.Orthonormal

namespace Entropy
open Filter
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem orthogonal_constant {J : Type} [Infinite J] (w : J → H) (x : H)
    (h : Pairwise fun i j => ⟪w i,w j⟫_ℂ = 0)
    {c : ℝ} (hn : ∀ i, ‖w i‖ = c) {a : ℂ} (he : ∀ i, ⟪w i,x⟫_ℂ = a) : a = 0 := by
  classical
  by_cases hc : c = 0
  · let i := Classical.arbitrary J
    have hz := norm_eq_zero.mp ((hn i).trans hc)
    rw [← he i,hz,inner_zero_left]
  let v := fun i => (c : ℂ)⁻¹ • w i
  have hp : 0 ≤ c := (hn (Classical.arbitrary J)) ▸ norm_nonneg _
  have hv : Orthonormal ℂ v := by
    constructor
    · intro i
      simp [v,norm_smul,hn,abs_of_nonneg hp,hc]
    intro i j hij
    simp [v,inner_smul_left,inner_smul_right,h hij]
  have hs := (hv.inner_products_summable x).tendsto_cofinite_zero
  have ht : Tendsto (fun i : J => ‖⟪v i,x⟫_ℂ‖^2) cofinite
      (nhds (‖starRingEnd ℂ (c : ℂ)⁻¹ * a‖ ^ 2)) := by
    simpa only [v,inner_smul_left,he] using
      (tendsto_const_nhds (f := (cofinite : Filter J)) (x := ‖starRingEnd ℂ (c : ℂ)⁻¹ * a‖ ^ 2))
  simpa [hc] using tendsto_nhds_unique ht hs

variable [CompleteSpace H]

theorem infinite_motion_kills (P : H →L[ℂ] H)
    (hs : ∀ u v, ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ) (hi : ∀ u, P (P u) = P u)
    (T : H →L[ℂ] H) (v : H) (A : Set G) (hA : A.Infinite) (w : G → H)
    (hn : ∀ i ∈ A, ‖w i‖ = ‖v‖) (ho : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ⟪w i,w j⟫_ℂ = 0)
    (hm : ∀ i ∈ A, ∃ W ∈ unitary (H →L[ℂ] H), W (T v) = T (w i) ∧
      ∀ z, P z = z → W z = z) : P (T v) = 0 := by
  haveI := Set.infinite_coe_iff.mpr hA
  let z := P (T v)
  have he (i : A) : ⟪w i,T.adjoint z⟫_ℂ = ⟪z,z⟫_ℂ := by
    obtain ⟨W,hW,hw,hz⟩ := hm i i.property
    rw [ContinuousLinearMap.adjoint_inner_right,← hw]
    conv_lhs => rhs; rw [← hz z (hi _)]
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply,hW.1,ContinuousLinearMap.one_apply]
    exact ((hs (T v) z).trans (congrArg (fun b => ⟪T v,b⟫_ℂ) (hi _))).symm
  exact inner_self_eq_zero.mp (orthogonal_constant (fun i : A => w i) _
    (fun i j hij => ho i i.property j j.property (fun e => hij (Subtype.ext e)))
    (fun i => hn i i.property) he)

end
end Entropy
