import Entropy.Matrix.CoupledRepresentation

namespace Entropy
open UniformSpace MulOpposite
open scoped InnerProductSpace
noncomputable section

variable {X : Type} (K : PositiveKernel X) (g : X → X)
  (hi : ∀ x y, K.coeff (g x) (g y) = K.coeff x y)

include hi in
theorem kernel_isometric (a : kernelPre K) : ‖kernelLinear K g a‖ = ‖a‖ := by
  have he : ⟪kernelLinear K g a,kernelLinear K g a⟫_ℂ = ⟪a,a⟫_ℂ := by
    rw [kernel_linear_inner]
    simp only [hi]
    rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜 := ℂ),he,
    norm_sq_eq_re_inner (𝕜 := ℂ)]

def kernelMotion (hi : ∀ x y, K.coeff (g x) (g y) = K.coeff x y) :
    kernelHilbert K →L[ℂ] kernelHilbert K :=
  ((kernelLinear K g).mkContinuous 1 (fun a => by rw [kernel_isometric K g hi,one_mul])).completion

include hi in
theorem motion_point (x : X) :
    kernelMotion K g hi (kernelPoint K x) = kernelPoint K (g x) := by
  change kernelMotion K g hi ((kernelBasis K x : kernelPre K) : kernelHilbert K) = _
  simp only [kernelMotion,ContinuousLinearMap.completion_apply_coe,LinearMap.mkContinuous_apply,
    kernel_linear_basis]
  rfl

include hi in
theorem motion_norm (x : kernelHilbert K) : ‖kernelMotion K g hi x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x => simp [kernelMotion,kernel_isometric K g hi]

variable {M A B : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [Group G] (p : VectorPairing M H) (u : Channel A M) (v : Channel B M)
  (α : G →* (A ≃⋆ₐ[ℂ] A)) (β : G →* (B ≃⋆ₐ[ℂ] B))
  (hinv : ∀ t x y, p.form (u (α t x)) (v (β t y)) = p.form (u x) (v y))

include hinv in
theorem coupling_shift :
    ∃ U : G →* (couplingSpace p u v ≃ₗᵢ[ℂ] couplingSpace p u v),
      (∀ t, U t (couplingVector p u v) = couplingVector p u v) ∧
      (∀ t x y, U t (couple p u v x y) = couple p u v (α t x) (β t y)) ∧
      (∀ t a z, U t (couplingLeftHom p u v a z) = couplingLeftHom p u v (α t a) (U t z)) ∧
      (∀ t b z, U t (couplingRightHom p u v (op b) z) =
        couplingRightHom p u v (op (β t b)) (U t z)) := by
  let F := fun t (x : A × B) => (α t x.1,β t x.2)
  let k := couplingKernel p u v
  have he (t : G) (x y : A × B) : k.coeff (F t x) (F t y) = k.coeff x y := by
    simpa only [map_mul,map_star] using hinv t (star x.1 * y.1) (y.2 * star x.2)
  let T := fun t => kernelMotion k (F t) (he t)
  have ha (t : G) (x : A) (y : B) : T t (couple p u v x y) = couple p u v (α t x) (β t y) :=
    motion_point k (F t) (he t) (x,y)
  have h1 : T 1 = 1 := by
    apply coupled_ext
    intro x y
    rw [ha,map_one,map_one]
    rfl
  have hm (s t : G) : T (s*t) = T s * T t := by
    apply coupled_ext
    intro x y
    rw [ContinuousLinearMap.mul_apply,ha,ha,ha,map_mul,map_mul]
    rfl
  let U : G →* (couplingSpace p u v ≃ₗᵢ[ℂ] couplingSpace p u v) := {
    toFun t := {
      toLinearEquiv := {
        toLinearMap := (T t).toLinearMap
        invFun := T t⁻¹
        left_inv z := by
          change (T t⁻¹ * T t) z = z
          rw [← hm,inv_mul_cancel,h1,ContinuousLinearMap.one_apply]
        right_inv z := by
          change (T t * T t⁻¹) z = z
          rw [← hm,mul_inv_cancel,h1,ContinuousLinearMap.one_apply] }
      norm_map' := motion_norm k (F t) (he t) }
    map_one' := LinearIsometryEquiv.ext (fun z => DFunLike.congr_fun h1 z)
    map_mul' s t := LinearIsometryEquiv.ext (fun z => DFunLike.congr_fun (hm s t) z) }
  refine ⟨U,fun t => ?_,ha,?_,?_⟩
  · change T t (couple p u v 1 1) = couple p u v 1 1
    rw [ha,map_one,map_one]
  · intro t a z
    suffices T t * coupledLeft p u v a = coupledLeft p u v (α t a) * T t from
      DFunLike.congr_fun this z
    apply coupled_ext
    intro x y
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,coupled_left,ha,ha,
      coupled_left,map_mul]
  · intro t b z
    suffices T t * coupledRight p u v b = coupledRight p u v (β t b) * T t from
      DFunLike.congr_fun this z
    apply coupled_ext
    intro x y
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,coupled_right,ha,ha,
      coupled_right,map_mul]

end
end Entropy
