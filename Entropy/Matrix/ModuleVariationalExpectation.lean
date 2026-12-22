import Entropy.Matrix.ModuleVariationalGeneration
import Entropy.Matrix.ModuleVariationalBlocks
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ξ : H)

theorem module_eigen_one (a : H →L[ℂ] H) :
    stateEigen B ξ 1 a ↔ a ∈ stateCentralizer B ξ := by
  rw [stateCentralizer_iff]
  simp only [stateEigen,Complex.ofReal_one,one_mul]
  rfl

theorem module_eigen_expectation (h : eigenSpanState B ξ) (x : H →L[ℂ] H) (hx : x ∈ B.commutant) :
    ∃ y ∈ stateCentralizer B.commutant ξ, ∀ v ∈ vectorOrbit (stateCentralizer B ξ) ξ,
      ∀ w ∈ vectorOrbit (stateCentralizer B ξ) ξ, ⟪w,x v⟫_ℂ = ⟪w,y v⟫_ℂ := by
  obtain ⟨y,hy⟩ := module_eigen_blocks B ξ x
  have hm : y ∈ B.commutant := by
    apply module_eigen_generation B ξ h y
    intro c hc a ha
    ext v
    refine closure_minimal (s := (Submodule.span ℂ (eigenVectors B ξ) : Set H))
      (t := {z | y (a z) = a (y z)}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) (h.2 v)
    intro z hz
    change y (a z) = a (y z)
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hu hv => simp only [map_add,hu,hv]
    | smul _ _ _ hu => simp [hu]
    | mem _ hz =>
      obtain ⟨b,d,_,hb,rfl⟩ := hz
      apply eigen_ext B ξ h.2
      intro e f _ he
      have h₁ := hy _ _ (eigen_multiply B ξ ha hb) _ _ he
      have h₂ := hy _ _ hb _ _ (eigen_multiply B ξ (reciprocal_eigen B ξ hc ha) he)
      have heq : d^2 = c⁻¹^2 * f^2 ↔ c^2*d^2 = f^2 := by
        rw [inv_pow]
        constructor
        · intro e
          rw [e,mul_inv_cancel_left₀ (pow_ne_zero 2 hc.ne')]
        · intro e
          rw [← e,inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')]
      simp only [ContinuousLinearMap.mul_apply,heq] at h₁ h₂
      have hax := DFunLike.congr_fun (mem_commutant_iff.mp hx a ha.1) (b ξ)
      simp only [ContinuousLinearMap.mul_apply] at hax
      rw [← hax] at h₁
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right] at h₂
      rw [← inner_conj_symm,← inner_conj_symm (e ξ) (a (y (b ξ))),h₁,h₂]
  let C := stateCentralizer B ξ
  let S := vectorOrbit C ξ
  have hv (v : H) (hv : v ∈ S) (w : H) (hw : w ∈ S) : ⟪y v,w⟫_ℂ = ⟪x v,w⟫_ℂ := by
    refine closure_minimal (s := Set.range (fun a : C.toStarSubalgebra => a.val ξ))
      (t := {z | ⟪y z,w⟫_ℂ = ⟪x z,w⟫_ℂ}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hv
    rintro _ ⟨a,rfl⟩
    refine closure_minimal (s := Set.range (fun b : C.toStarSubalgebra => b.val ξ))
      (t := {z | ⟪y (a.val ξ),z⟫_ℂ = ⟪x (a.val ξ),z⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hw
    rintro _ ⟨b,rfl⟩
    exact (hy 1 _ ((module_eigen_one B ξ _).mpr a.property) 1 _
      ((module_eigen_one B ξ _).mpr b.property)).trans (if_pos rfl)
  have hp : y ξ = S.starProjection (x ξ) := by
    apply eigen_ext B ξ h.2
    intro a c _ ha
    rw [← inner_conj_symm,← inner_conj_symm (a ξ) (S.starProjection (x ξ))]
    by_cases he : c^2 = 1
    · rw [he] at ha
      have hs : a ξ ∈ S := orbit_invariant ξ ((module_eigen_one B ξ _).mp ha) (orbit_self ξ _)
      rw [hv _ (orbit_self ξ _) _ hs,Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hs]
    have h1 : stateEigen B ξ 1 1 := (module_eigen_one B ξ _).mpr C.one_mem
    have hz : ⟪y ξ,a ξ⟫_ℂ = 0 := (hy 1 1 h1 _ _ ha).trans (if_neg (Ne.symm he))
    have hs : ⟪S.starProjection (x ξ),a ξ⟫_ℂ = 0 := by
      refine closure_minimal (s := Set.range (fun b : C.toStarSubalgebra => b.val ξ))
        (t := {z | ⟪z,a ξ⟫_ℂ = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const)
        (S.starProjection_apply_mem _)
      rintro _ ⟨b,rfl⟩
      exact eigen_orthogonal ξ B ((module_eigen_one B ξ _).mpr b.property) ha he
    rw [hz,hs]
  refine ⟨y,?_,?_⟩
  · apply (module_orbit_central B.commutant ξ
      (module_eigen_test _ _ (module_eigen_dual B ξ h).1) hm).mpr
    rw [← module_eigen_orbit B ξ h,hp]
    exact S.starProjection_apply_mem _
  intro v h' w k
  rw [← inner_conj_symm,← inner_conj_symm w (y v),hv v h' w k]
end
end Entropy
