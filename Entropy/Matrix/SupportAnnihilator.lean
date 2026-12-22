import Entropy.Matrix.SupportedChain

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

theorem support_annihilator {x : H →L[ℂ] H} (hx : x ∈ M) (he : x v = 0) :
    x * orbitSupport M v = 0 := by
  have hh : ∀ y ∈ vectorOrbit M.commutant v, x y = 0 := by
    intro y hy
    refine closure_minimal (s := Set.range (fun a : M.commutant.toStarSubalgebra => a.val v))
      (t := {z | x z = 0}) ?_ (isClosed_eq x.continuous continuous_const) hy
    rintro _ ⟨b,rfl⟩
    change x (b.val v) = 0
    rw [← ContinuousLinearMap.mul_apply,mem_commutant_iff.mp b.property _ hx,
      ContinuousLinearMap.mul_apply,he,map_zero]
  exact ContinuousLinearMap.ext fun y => hh _ (Submodule.starProjection_apply_mem _ y)

theorem support_commutes {A : VonNeumannAlgebra H} (ha : A ≤ M)
    (h : ∀ x ∈ M, x v = 0 → ∀ a ∈ A, x (a v) = 0) :
    orbitSupport M v ∈ A.commutant := by
  let p := orbitSupport M v
  have hp := orbit_support_mem M v
  have hv : p v = v := orbit_support_fixed M v (orbitPoint M v)
  have he (a) (ha' : a ∈ A) : p * a * p = a * p := by
    have hz := h (1-p) (M.sub_mem M.one_mem hp) (by
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,hv,sub_self]) a ha'
    have he := support_annihilator M v (M.mul_mem (M.sub_mem M.one_mem hp) (ha ha')) hz
    rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at he
    exact he.symm
  apply mem_commutant_iff.mpr
  intro a ha'
  have hh := congrArg star (he (star a) (A.toStarSubalgebra.star_mem' ha'))
  simp only [star_mul,star_star,show star p = p from orbit_support_star M v,← mul_assoc] at hh
  exact (he a ha').symm.trans hh

theorem support_in_conditioning {I : Type} [Fintype I] [DecidableEq I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) {A C : VonNeumannAlgebra H}
    (hf : representsFactor A f) (hc : A ≤ C.commutant)
    (h : ∀ x ∈ A ⊔ C, x v = 0 → ∀ a ∈ A, x (a v) = 0) :
    orbitSupport (A ⊔ C) v ∈ C := by
  have hp := support_commutes (A ⊔ C) v le_sup_left h
  have hq := orbit_support_mem (A ⊔ C) v
  let B := (A ⊔ C).commutant
  have hh : A ⊔ B ≤ (A.commutant ⊓ B.commutant).commutant :=
    sup_le (vn_commute_flip inf_le_left) (vn_commute_flip inf_le_right)
  apply (commutant_commutant C).le
  apply mem_commutant_iff.mpr
  intro y hy
  rw [relative_commutant_join f hf hc] at hy
  have hb : orbitSupport (A ⊔ C) v ∈ B.commutant := (commutant_commutant _).ge hq
  exact (mem_commutant_iff.mp (hh hy) _ (vn_inf_mem hp hb)).symm
end
end Entropy
