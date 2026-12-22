import Entropy.Matrix.DomainAction
import Entropy.Matrix.ScalarCenter
import Entropy.Matrix.Average
namespace Entropy
open Matrix Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1300000
variable {M Z : AlgebraData} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (s : ModularModel M H) (q : VectorPairing Z K)
  (hz : ∀ z : Z, ∃ c : ℂ, z = c • (1 : Z))

def domainUnit (Z : AlgebraData) : (sumAlgebra (fun _ : Unit => Unit)).carrier →⋆ₐ[ℂ] Z where
  toFun a := a () () () • (1 : Z)
  map_zero' := by exact zero_smul ℂ _
  map_one' := by change (1 : Matrix Unit Unit ℂ) () () • (1 : Z) = _; simp
  map_add' := by intros; simp [add_smul]
  map_mul' a b := by
    change (a () * b ()) () () • (1 : Z) = _
    rw [Matrix.mul_apply,Fintype.sum_unique,smul_mul_assoc,one_mul,mul_smul]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by simp [star_smul,star_apply]

def domainAverage (Z : AlgebraData) : Channel M Z :=
  (homChannel (domainUnit Z)).comp (vectorChannel s (fun _ : Unit => s.ξ) (fun _ => s.norm))

theorem domain_average_apply (x : M) :
    domainAverage s Z x = (modularPair s).form x 1 • (1 : Z) := by
  rw [modular_formula,star_one,s.one,s.fixed]
  rfl

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]

theorem domain_marginal (u : Channel (fullMatrix I) M) :
    matrixSiteEntropy q ((domainAverage s Z).comp u) = matrixSiteEntropy (modularPair s) u := by
  let v := (domainAverage s Z).comp u
  unfold matrixSiteEntropy
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  have he := pairing_left q v v (single j i 1)
  have he' := pairing_left (modularPair s) u u (single j i 1)
  simp [trace_mul_single] at he he'
  have hv : v (single j i 1) = (modularPair s).form (u (single j i 1)) 1 • (1 : Z) := domain_average_apply s _
  rw [hv] at he
  simp [q.unit] at he
  exact he.trans he'.symm

include hz in
theorem domain_product (u : Channel (fullMatrix I) Z) (v : Channel (fullMatrix J) Z) :
    conditionalEntropy (jointDensity q u v) = matrixSiteEntropy q u := by
  let ρ := jointDensity q u v
  have h : ρ = productDensity (marginalA ρ) (marginalB ρ) := by
    apply density_ext
    ext ⟨i,k⟩ ⟨j,l⟩
    have ha := pairing_left q u v (single j i 1)
    have hb := pairing_right q u v (single k l 1)
    simp [transpose_single,trace_mul_single] at ha hb
    change q.form (u (single j i 1)) (v (single k l 1)) =
      (marginalA (jointDensity q u v)).matrix i j * (marginalB (jointDensity q u v)).matrix k l
    rw [ha,hb]
    obtain ⟨c,hc⟩ := hz (u (single j i 1))
    rw [hc]
    simp [q.unit]
  have he : vonEntropy ρ = vonEntropy (marginalA ρ) + vonEntropy (marginalB ρ) :=
    (congrArg vonEntropy h).trans (entropy_product _ _)
  change vonEntropy ρ - vonEntropy (marginalB ρ) = _
  rw [he,add_sub_cancel_right]
  exact congrArg vonEntropy (pairing_fixed_left q u v u)

include hz in
theorem domain_scalar_tests (u : Channel (fullMatrix I) Z) :
    sInf (matrixTestValues q u) = matrixSiteEntropy q u := by
  have he : matrixTestValues q u = {matrixSiteEntropy q u} := by
    ext x
    constructor
    · rintro ⟨J,_,_,_,v,rfl⟩
      exact domain_product q hz u v
    rintro (rfl : x = _)
    exact ⟨I,_,_,_,u,domain_product q hz u u⟩
  rw [he,csInf_singleton]

variable {ι : Type} [DecidableEq ι] {T : AlgebraData}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (d : StrongDual ℂ Y ≃ₗᵢ[ℂ] Z) (β : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z))

omit [DecidableEq ι] in
include q hz in
theorem domain_scalar_generating (S : TensorSystem (FreeGroup ι) T) (φ : Channel T Z)
    (he : ∀ g x, φ (S.shift g x) = β g (φ x)) :
    Generating d S β φ := by
  refine ⟨inferInstance,he,fun D u => subset_closure ?_⟩
  let j : Z.carrier →⋆ₐ[ℂ] (S.block ∅).carrier := scalarInclusion q hz
  refine ⟨⟨∅,(homChannel j).comp u⟩,?_⟩
  funext x w
  change d.symm (φ (S.incl ∅ (j (u x)))) w = d.symm (u x) w
  obtain ⟨c,hc⟩ := hz (u x)
  rw [hc,map_smul,map_one,map_smul,map_one,map_smul,φ.unital]
end
end Entropy
