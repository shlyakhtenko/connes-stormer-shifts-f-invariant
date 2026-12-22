import Entropy.Matrix.StandardTransfer

namespace Entropy
open ClosedSubmodule Complex VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H)
  (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
  (hs : ∀ a ∈ B, a v = 0 → a = 0)

theorem common_orbit_offset_zero (x : H) (hx : x ∈ realOrbit B v)
    (b : selfAdjoint B.commutant.toStarSubalgebra) (he : b.val.val v = x) :
    tomitaOffset (orbitStandard B v hc hs) x = 0 := by
  have h₁ : realProj (realOrbit B v) x = x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hx
    intro y _
    simp
  have h₂ : realProj (realOrbit B v).mulI x = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) ?_
    intro y hy
    change y ∈ (realOrbit B v).mulI at hy
    rw [mem_mapEquiv_iff,scalarSMulCLE_symm_apply,Units.smul_def,Units.val_inv_eq_inv_val,
      val_UnitI,inv_I] at hy
    have h := real_orbit_im B v hy b
    rw [he] at h
    rw [sub_zero,real_inner_comm,inner_real_eq_re_inner]
    simpa [inner_smul_left] using h
  change realProj (realOrbit B v) x + realProj (realOrbit B v).mulI x - x = 0
  rw [h₁,h₂,add_zero,sub_self]

theorem orbit_offset_zero : tomitaOffset (orbitStandard B v hc hs) v = 0 :=
  common_orbit_offset_zero B v hc hs v (real_orbit_mem B v ⟨1,IsSelfAdjoint.one _⟩)
    ⟨1,IsSelfAdjoint.one _⟩ rfl

theorem modular_kernel_fixed [Nontrivial H] (S : StandardSubspace H)
    (h : tomitaOffset S v = 0) (t : ℝ) : modularPhase S t v = v := by
  let J := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hj (x : ℂ) : tomitaOffset S (J x) = J ((0 : ℂ →L[ℂ] ℂ) x) := by
    change tomitaOffset S (x • v) = J 0
    rw [map_smul,h,smul_zero,map_zero]
  have he (f : ℝ → ℝ) (hf : Continuous f) :
      cfc f (tomitaOffset S) v = J (algebraMap ℝ (ℂ →L[ℂ] ℂ) (f 0) 1) := by
    have hh := cfc_intertwine_on _ _ J (IsSelfAdjoint.zero _) (offset_selfadjoint S) hj
      (s := Set.Icc (-1:ℝ) 1) (by simp) (fun _ hx => abs_le.mp (arcSpec S hx)) hf.continuousOn 1
    rw [cfc_apply_zero] at hh
    simpa [J] using hh
  have hr (r : ℝ) : phaseRegularized S r v = v := by
    simp only [phaseRegularized,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
    refine (congrArg₂ (· + ·) (he _ (Complex.continuous_re.comp (phaseDamped_cont r)))
      (congrArg (Complex.I • ·) (he _ (Complex.continuous_im.comp (phaseDamped_cont r))))).trans ?_
    simp [J,arcPhase,arcLog,arcF]
  have hz := hr 0
  rw [phaseRegularized_zero] at hz
  exact (congrArg (modularPhase S t) hz.symm).trans ((modularPhase_apply S t v).trans (hr t))

theorem modular_orbit_fixed [Nontrivial H] (t : ℝ) :
    modularPhase (orbitStandard B v hc hs) t v = v :=
  modular_kernel_fixed v _ (orbit_offset_zero B v hc hs) t
end
end Entropy
