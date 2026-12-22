import Entropy.Matrix.TomitaSolution

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)


variable (r : ℂ) (b x : H →L[ℂ] H)
  (hb : b ∈ M.commutant) (hs : IsSelfAdjoint b)
  (hp : realProj (realOrbit M ξ) (r • x ξ) = realProj (realOrbit M ξ) (b ξ))

include hb hs hp in
theorem projected_real_equation (y : selfAdjoint M.toStarSubalgebra) :
    2 * ⟪b ξ,y.val.val ξ⟫_ℂ =
      star r * ⟪x ξ,y.val.val ξ⟫_ℂ + r * ⟪star y.val.val ξ,x ξ⟫_ℂ := by
  have h : ⟪r • x ξ,y.val.val ξ⟫_ℝ = ⟪b ξ,y.val.val ξ⟫_ℝ := by
    have h := congrArg (fun v => ⟪v,y.val.val ξ⟫_ℝ) hp
    dsimp only [realProj] at h
    have he := Submodule.starProjection_eq_self_iff.mpr
      (show y.val.val ξ ∈ (realOrbit M ξ).toSubmodule from real_orbit_mem M ξ y)
    rwa [Submodule.inner_starProjection_left_eq_right,
      Submodule.inner_starProjection_left_eq_right,he] at h
  have h₁ : star y.val.val = y.val.val := congrArg Subtype.val y.property.star_eq
  have h₂ := real_orbit_im M ξ (real_orbit_mem M ξ y)
    (⟨⟨b,hb⟩,Subtype.ext hs.star_eq⟩ : selfAdjoint M.commutant.toStarSubalgebra)
  change (⟪y.val.val ξ,b ξ⟫_ℂ).im = 0 at h₂
  have hi : (⟪b ξ,y.val.val ξ⟫_ℂ).im = 0 := by
    rw [← inner_conj_symm,Complex.conj_im,h₂,neg_zero]
  rw [inner_real_eq_re_inner,inner_real_eq_re_inner,inner_smul_left] at h
  rw [h₁,← inner_conj_symm (𝕜 := ℂ) (y.val.val ξ) (x ξ)]
  generalize ⟪x ξ,y.val.val ξ⟫_ℂ = z at h ⊢
  simp [Complex.mul_re] at h
  apply Complex.ext <;> simp [hi] <;> linarith

include hb hs hp in
theorem projected_equation {a : H →L[ℂ] H} (ha : a ∈ M) :
    2 * ⟪b ξ,a ξ⟫_ℂ = star r * ⟪x ξ,a ξ⟫_ℂ + r * ⟪star a ξ,x ξ⟫_ℂ := by
  let z : M.toStarSubalgebra := ⟨a,ha⟩
  let u := realPart z
  let v := imaginaryPart z
  have e : u.val.val + Complex.I • v.val.val = a :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  have h₁ := projected_real_equation M ξ r b x hb hs hp u
  have h₂ := projected_real_equation M ξ r b x hb hs hp v
  rw [← e,star_add,star_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_add_right,inner_add_right,inner_add_left,inner_smul_right,inner_smul_right,
    inner_smul_left,show (starRingEnd ℂ) (star Complex.I) = Complex.I from star_star _]
  linear_combination h₁ + Complex.I * h₂

end
end Entropy
