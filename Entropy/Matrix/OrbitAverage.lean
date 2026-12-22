import Entropy.Matrix.CentralOrbit

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) (t : ℝ)

/-- Averaging in the homogeneous space with a uniform lower bound on vector norms. -/
theorem eigen_average
    (hsep : ∀ x ∈ M, x ξ = 0 → x = 0) (hb : B ≤ stateCentralizer M ξ)
    (S : Set (H →L[ℂ] H)) (hne : S.Nonempty) (hcv : Convex ℝ S)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d)
    (hs : ∀ x ∈ S, stateEigen M ξ t x ∧ ‖x‖ ≤ c ∧ d ≤ ‖x ξ‖)
    (hi : ∀ u ∈ B, u ∈ unitary (H →L[ℂ] H) → ∀ x ∈ S, u * x * star u ∈ S) :
    ∃ z, stateEigen M ξ t z ∧ z ≠ 0 ∧ z ∈ B.commutant := by
  let T := (fun a : H →L[ℂ] H => a ξ) '' S
  have hT : Convex ℝ T := hcv.linear_image
    (show (H →L[ℂ] H) →ₗ[ℝ] H from
      { toFun := fun a => a ξ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
  obtain ⟨y,hy,hmin⟩ := least_vector T (hne.image _) hT
  obtain ⟨z,hz,rfl⟩ := eigen_cluster_vector M ξ t S c hc
    (fun a ha => ⟨(hs _ ha).1,(hs _ ha).2.1⟩) y hy
  have hlow : closure T ⊆ {w : H | d ≤ ‖w‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    rintro _ ⟨a,ha,rfl⟩
    exact (hs a ha).2.2
  refine ⟨z,hz,?_,commute_of_unitaries B z ?_⟩
  · intro he
    have h : d ≤ ‖z ξ‖ := hlow hy
    rw [he,ContinuousLinearMap.zero_apply,norm_zero] at h
    exact hd.not_ge h
  intro u hu hU
  have hmem := ((stateCentralizer_iff M ξ u).mp (hb hu)).1
  have he := hmin _ (conjugate_vector_closure M ξ hU (hb hu) S
    (fun a ha => ⟨(hs _ ha).1.1,hi u hu hU a ha⟩) z hz.1 hy)
    (conjugate_vector_norm M ξ hU (hb hu) z hz.1)
  have hh := hsep (u * z * star u - z) (M.toStarSubalgebra.sub_mem
    (M.mul_mem (M.mul_mem hmem hz.1) (M.toStarSubalgebra.star_mem' hmem)) hz.1)
    (by rw [ContinuousLinearMap.sub_apply,he,sub_self])
  have h := congrArg (fun a : H →L[ℂ] H => a * u) (sub_eq_zero.mp hh)
  simpa only [mul_assoc,hU.1,mul_one] using h

end
end Entropy
