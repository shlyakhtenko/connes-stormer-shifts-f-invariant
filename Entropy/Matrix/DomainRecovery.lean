import Entropy.Matrix.DomainFailure
import Entropy.Matrix.DomainLabels
import Entropy.Matrix.FaithfulVector
namespace Entropy
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : VonNeumannAlgebra H} (s : FaithfulNormalState N) (ht : ∀ a b, s.ρ (a*b) = s.ρ (b*a))
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (v : Channel (fullMatrix I) (vnData N))

include ht in
theorem domain_recovery {M : AlgebraData} (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : LabelPartition I M) (hv : ∀ x, (v x : N.toStarSubalgebra).val = π (labelChannel a x))
    (q : I → ℝ) (hq : ∀ j, s.ρ (v (single j j 1)) = (q j : ℂ)) :
    (∀ j k, j ≠ k → v (single j k 1) = 0) ∧
    matrixSiteEntropy (modularPair s.model) v = spectralSum q ∧
    sInf (matrixTestValues (modularPair s.model) v) = 0 := by
  have ho (j k) (hj : j ≠ k) : v (single j k 1) = 0 := by
    apply Subtype.ext
    rw [hv,label_single,if_neg hj,map_zero]
    rfl
  have hd (j) : (v (single j j 1) : N.toStarSubalgebra).val = π (a.atom j) := by
    rw [hv,label_single,if_pos rfl]
  let P : LabelPartition I (vnData N) := {
    atom := fun j => v (single j j 1)
    total := by rw [← map_sum,Matrix.sum_single_one,v.unital]
    adj := by
      intro j
      rw [← channel_star,star_eq_conjTranspose,conjTranspose_single,star_one]
    ortho := by
      intro j k
      apply Subtype.ext
      change (v (single j j 1) : N.toStarSubalgebra).val * (v (single k k 1) : N.toStarSubalgebra).val = _
      rw [hd,hd,← map_mul,a.ortho]
      split
      · exact (hd k).symm
      rw [map_zero]
      rfl }
  have he : v = labelChannel P := by
    apply channel_ext
    intro X
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B ha hb => rw [map_add,map_add,ha,hb]
    | h_std_basis j k z =>
      have hz : single j k z = z • single j k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hz,map_smul,map_smul,label_single]
      by_cases hj : j = k
      · subst k; rw [if_pos rfl]
      rw [ho j k hj,if_neg hj]
  have hp (j) : ⟪s.model.ξ,s.model.act (P.atom j) s.model.ξ⟫_ℂ = (q j : ℂ) := by
    rw [s.model_vector,s.model_act]
    have h := (s.vector_eq (P.atom j)).trans (hq j)
    rw [s.equiv_apply] at h
    exact h
  refine ⟨ho,?_⟩
  rw [he,← sum_tests_eq]
  refine ⟨label_site_entropy _ _ _ hp,(label_minimum _ _ _ hp ?_).csInf_eq⟩
  intro j
  rw [s.model_vector,s.model_act,s.model_act]
  exact state_trace_J s ht _

variable {T : AlgebraData} (ω : T →ₚ[ℂ] ℂ)

theorem domain_vector_eval (x : T) :
    ⟪cyclicVector ω,ω.gnsStarAlgHom x (cyclicVector ω)⟫_ℂ = ω x := by
  simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair ω 1 x

theorem domain_site_copy {M : AlgebraData} {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (p : VectorPairing M K)
    (u : Channel (fullMatrix I) M)
    (h : ∀ i j k l, (modularPair s.model).form (v (single i j 1)) (v (single k l 1)) =
      p.form (u (single i j 1)) (u (single k l 1))) :
    matrixSiteEntropy (modularPair s.model) v = matrixSiteEntropy p u := by
  unfold matrixSiteEntropy
  apply congrArg vonEntropy
  apply congrArg marginalA
  apply density_ext
  ext i j
  exact h j.1 i.1 i.2 j.2
end
end Entropy
