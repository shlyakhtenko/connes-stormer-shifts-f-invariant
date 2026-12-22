import Entropy.Matrix.CircleSplit
import Entropy.Matrix.SpatialNormal
namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}


variable {I : Type} {l : Filter I} (D : I → H →L[ℂ] H)

def eventualPhase (l : Filter I) (D : I → H →L[ℂ] H) (a : H →L[ℂ] H) (z : Circle) :=
  ∀ᶠ i in l, D i*a = (z : ℂ) • (a*D i)

omit [CompleteSpace H] in
theorem eventualPhase.mul {a b : H →L[ℂ] H} {z w : Circle}
    (h : eventualPhase l D a z) (k : eventualPhase l D b w) :
    eventualPhase l D (a*b) (z*w) := by
  filter_upwards [h,k] with i hi ki
  rw [← mul_assoc,hi,smul_mul_assoc,mul_assoc a,ki,mul_smul_comm,smul_smul,Circle.coe_mul,mul_assoc]

theorem phase_diagonal_inner {u a b : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (hc : u ∈ stateCentralizer M ξ) (ha : a ∈ M) (hb : b ∈ M)
    {z w : Circle} (h : u*a = (z : ℂ) • (a*u)) (k : u*b = (w : ℂ) • (b*u)) :
    ⟪a ξ,b ξ⟫_ℂ = ⟪(z : ℂ) • a ξ,(w : ℂ) • b ξ⟫_ℂ := by
  obtain ⟨hm,he⟩ := (stateCentralizer_iff M ξ u).mp hc
  have e (x y : H →L[ℂ] H) : ⟪x ξ,y ξ⟫_ℂ = vecForm ξ (star x*y) := by
    change _ = ⟪ξ,star x (y ξ)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have h₁ : ⟪a ξ,b ξ⟫_ℂ = ⟪(u*a) ξ,(u*b) ξ⟫_ℂ := by
    rw [e,e (u*a),star_mul,mul_assoc,← mul_assoc (star u),hu.1,one_mul]
  have h₂ : ⟪(a*u) ξ,(b*u) ξ⟫_ℂ = ⟪a ξ,b ξ⟫_ℂ := by
    have he' := he (star u*(star a*b))
      (M.mul_mem (M.toStarSubalgebra.star_mem' hm) (M.mul_mem (M.toStarSubalgebra.star_mem' ha) hb))
    change vecForm ξ (u*(star u*(star a*b))) = vecForm ξ (star u*(star a*b)*u) at he'
    rw [← mul_assoc,hu.2,one_mul] at he'
    rw [e,e a b,star_mul,he']
    simp only [mul_assoc]
  rw [h,k,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_left,
    inner_smul_right,h₂] at h₁
  rw [inner_smul_left,inner_smul_right]
  exact h₁

def phaseTotal (l : Filter I) (D : I → H →L[ℂ] H) (M : VonNeumannAlgebra H) (ξ : H) :=
  ∀ P : Submodule ℂ H, (∀ a ∈ M, ∀ z, eventualPhase l D a z → a ξ ∈ P) → Dense (P : Set H)

theorem phase_unitary [l.NeBot]
    (hu : ∀ i, D i ∈ unitary (H →L[ℂ] H)) (hc : ∀ i, D i ∈ stateCentralizer M ξ)
    (ht : phaseTotal l D M ξ) :
    ∃ W : H ≃ₗᵢ[ℂ] H, ∀ a ∈ M, ∀ z, eventualPhase l D a z → W (a ξ) = (z : ℂ) • a ξ := by
  let A := {p : (H →L[ℂ] H) × Circle // p.1 ∈ M ∧ eventualPhase l D p.1 p.2}
  let X : A → H := fun p => p.val.1 ξ
  let Y : A → H := fun p => (p.val.2 : ℂ) • X p
  have hx := ht (Submodule.span ℂ (Set.range X)) (fun a ha z h =>
    Submodule.subset_span (Set.mem_range_self (f := X) ⟨(a,z),ha,h⟩))
  have hy := ht (Submodule.span ℂ (Set.range Y)) (by
    intro a ha z h
    let p : A := ⟨(a,z),ha,h⟩
    have e := (Submodule.span ℂ (Set.range Y)).smul_mem (↑(z⁻¹) : ℂ)
      (Submodule.subset_span (Set.mem_range_self (f := Y) p))
    change (↑(z⁻¹) : ℂ) • ((z : ℂ) • a ξ) ∈ _ at e
    rwa [smul_smul,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_smul] at e)
  obtain ⟨W,hW⟩ := gram_unitary X Y hx hy (by
    intro p q
    obtain ⟨i,h,k⟩ := (Filter.Eventually.and p.property.2 q.property.2).exists
    exact phase_diagonal_inner (hu i) (hc i) p.property.1 q.property.1 h k)
  exact ⟨W,fun a ha z h => hW ⟨(a,z),ha,h⟩⟩

end
end Entropy
