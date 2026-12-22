import Entropy.Matrix.DualEquation

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


local notation "S" => orbitStandard M ξ hc hs
local notation "C" => tomitaDifference S
local notation "A" => tomitaSum S
local notation "B" => tomitaComplement S

omit [Nontrivial H] in
theorem difference_real_dense {p : H → Prop} (hp : IsClosed {x | p x})
    (h : ∀ a : selfAdjoint M.toStarSubalgebra, p (C (a.val.val ξ))) :
    ∀ v ∈ realOrbit M.commutant ξ, p v := by
  have he (x : H) : p (C (realProj (realOrbit M ξ) x)) :=
    closure_minimal (s := Set.range (realOrbitMap M ξ))
      (t := C ⁻¹' {z | p z}) (by rintro _ ⟨a,rfl⟩; exact h a)
      (hp.preimage (C).continuous) ((realOrbit M ξ).toSubmodule.starProjection_apply_mem x)
  have ht (v : H) : p (v - realProj (realOrbit M ξ).mulI v) := by
    refine (difference_dense S).induction_on (p := fun y =>
      p (y - realProj (realOrbit M ξ).mulI y)) v (hp.preimage
        (show Continuous (fun y => y - realProj (realOrbit M ξ).mulI y) by fun_prop)) ?_
    intro x
    have h₁ := diff_proj S x
    erw [← h₁]
    exact he x
  intro v hv
  rw [commutant_orbit_eq M ξ hc] at hv
  have hz : realProj (realOrbit M ξ).mulI v = 0 := by
    change v ∈ (realOrbit M ξ).mulI.toSubmoduleᗮ at hv
    rwa [← Submodule.ker_starProjection] at hv
  simpa only [hz,sub_zero] using ht v

theorem commutation_test (X : H →L[ℂ] H)
    (ht : ∀ b ∈ M, IsSelfAdjoint b → ∀ y ∈ M.commutant, IsSelfAdjoint y →
      (∀ v : H, (2 : ℂ) • C (b (C v)) = A (y (B v)) + B (y (A v))) → y * X = X * y) :
    X ∈ M := by
  have hm (y : H →L[ℂ] H) (hy : y ∈ M.commutant) (hsa : IsSelfAdjoint y)
      (a b : M.toStarSubalgebra) :
      ⟪a.val (y ξ),X (b.val ξ)⟫_ℂ = ⟪a.val ξ,X (b.val (y ξ))⟫_ℂ ↔
      ⟪a.val ξ,(y * X) (b.val ξ)⟫_ℂ = ⟪a.val ξ,(X * y) (b.val ξ)⟫_ℂ := by
    have e (c : M.toStarSubalgebra) : c.val (y ξ) = y (c.val ξ) :=
      DFunLike.congr_fun (mem_commutant_iff.mp hy _ c.property) ξ
    rw [e,e,← ContinuousLinearMap.adjoint_inner_right y,← ContinuousLinearMap.star_eq_adjoint,
      hsa.star_eq]
    rfl
  have h (y : selfAdjoint M.commutant.toStarSubalgebra) : y.val.val * X = X * y.val.val := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    refine hc.induction_on₂ (p := fun w v =>
      ⟪w,(y.val.val * X) v⟫_ℂ = ⟪w,(X * y.val.val) v⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ w v
    intro a b
    apply (hm _ y.val.property (congrArg Subtype.val y.property.star_eq) a b).mp
    refine difference_real_dense M ξ hc hs
      (p := fun u => ⟪a.val u,X (b.val ξ)⟫_ℂ = ⟪a.val ξ,X (b.val u)⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ _ (real_orbit_mem M.commutant ξ y)
    intro z
    have hz : IsSelfAdjoint z.val.val := congrArg Subtype.val z.property.star_eq
    obtain ⟨q,hq,hq',_,he,he'⟩ := dual_equation M ξ hc hs _ z.val.property hz
    rw [← he]
    exact (hm q hq hq' a b).mpr (by rw [ht _ z.val.property hz q hq hq' he'])
  apply (commutant_commutant M).le
  apply mem_commutant_iff.mpr
  intro y hy
  let u : M.commutant.toStarSubalgebra := ⟨y,hy⟩
  have e : (realPart u).val.val + Complex.I • (imaginaryPart u).val.val = y :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart u)
  rw [← e,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h,h]

end
end Entropy
