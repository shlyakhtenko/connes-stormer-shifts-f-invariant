import Entropy.Matrix.IntertwinerExtension

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : AlgebraData} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
  (ξ : H) (Ω : K)

attribute [local instance] vpGroup vpSpace
variable (hξ : DenseRange (fun a => π a ξ))
  (hm : ∀ a, ⟪Ω,ρ a Ω⟫_ℂ = ⟪ξ,π a ξ⟫_ℂ)

include hξ hm in
theorem marginal_isometry :
    ∃ V : H →L[ℂ] K, (∀ z, ‖V z‖ = ‖z‖) ∧ V ξ = Ω ∧ ∀ a z, V (π a z) = ρ a (V z) := by
  let e : A →ₗ[ℂ] H := {
    toFun a := π a ξ
    map_add' := fun a b => by rw [map_add]; rfl
    map_smul' := fun r a => by rw [map_smul]; rfl }
  let f : A →ₗ[ℂ] K := {
    toFun a := ρ a Ω
    map_add' := fun a b => by rw [map_add]; rfl
    map_smul' := fun r a => by rw [map_smul]; rfl }
  have hn (a : A) : ‖f a‖ = ‖e a‖ := by
    change ‖ρ a Ω‖ = ‖π a ξ‖
    have hh := hm (star a * a)
    simp only [map_mul,map_star,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at hh
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq_eq_re_inner (𝕜 := ℂ),hh,
      norm_sq_eq_re_inner (𝕜 := ℂ)]
  let V := f.extendOfNorm e
  have he (a : A) : V (π a ξ) = ρ a Ω :=
    LinearMap.extendOfNorm_eq (f := f) (e := e) hξ ⟨1,fun b => by rw [hn,one_mul]⟩ a
  refine ⟨V,?_,by simpa using he 1,?_⟩
  · intro z
    refine hξ.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) z
    rintro _ ⟨a,rfl⟩
    change ‖V (π a ξ)‖ = _
    rw [he]
    exact hn a
  · intro a z
    refine hξ.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) z
    rintro _ ⟨b,rfl⟩
    change V (π a (π b ξ)) = ρ a (V (π b ξ))
    rw [he,← ContinuousLinearMap.mul_apply,← map_mul,he,map_mul,ContinuousLinearMap.mul_apply]

include hξ hm in
theorem marginal_extension (Y : I → K →L[ℂ] K) (hc : ∀ i a, Commute (ρ a) (Y i))
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ i, Y i (ρ a Ω) = z} : Set K)) :
    ∃ Φ : (normalClosure π).toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K),
      Function.Injective Φ ∧ (∀ a, Φ (normalInclusion π a) = ρ a) ∧
      (∀ a, ⟪Ω,Φ a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ) ∧
      (∀ x y, ∃ w : vectorSpacePredual (normalClosure π),
        ∀ a, ⟪x,Φ a y⟫_ℂ = (concretePredual (normalClosure π)).symm a w) ∧
      ∀ a, Φ a ∈ normalClosure ρ := by
  obtain ⟨V,hn,hv,hi⟩ := marginal_isometry π ρ ξ Ω hξ hm
  let W : Option I → H →L[ℂ] K := fun i => i.elim V fun j => (Y j).comp V
  have hw (i : Option I) (x : A) (z : H) : W i (π x z) = ρ x (W i z) := by
    cases i with
    | none => exact hi x z
    | some j =>
      change Y j (V (π x z)) = ρ x (Y j (V z))
      rw [hi]
      exact DFunLike.congr_fun (hc j x).eq.symm (V z)
  have hd' : DenseRange (inducedSum (normalClosure π) W 1) := by
    change Dense (LinearMap.range (inducedSum (normalClosure π) W 1) : Set K)
    rw [inducedSum,Finsupp.range_linearCombination]
    apply hd.mono
    apply Submodule.span_mono
    rintro _ ⟨a,i,rfl⟩
    refine ⟨(some i,π a ξ),?_⟩
    change Y i (V (π a ξ)) = _
    rw [hi,hv]
  obtain ⟨Φ,he,ha,hp,hc'⟩ := normal_action_extension π ρ W hw hd'
  have hv' (a : (normalClosure π).toStarSubalgebra) (z : H) : Φ a (V z) = V (a.val z) :=
    ha a none z
  let L : H →ₗᵢ[ℂ] K := ⟨V.toLinearMap,hn⟩
  refine ⟨Φ,?_,he,?_,hp,hc'⟩
  · intro a b h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    apply L.injective
    exact (hv' a z).symm.trans ((DFunLike.congr_fun h (V z)).trans (hv' b z))
  · intro a
    rw [← hv,hv']
    exact L.inner_map_map _ _

end
end Entropy
