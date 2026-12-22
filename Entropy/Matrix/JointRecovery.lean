import Entropy.Matrix.JointCompression
import Entropy.Matrix.JointCommutant
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ
local notation "p" => modularPair s.model

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (W : I → s.ρ.GNS →L[ℂ] K) (d : I → I → vnData M)
  (hd : ∀ i j z, s.ρ.gnsStarAlgHom (d i j) z = s.model.J
    (((W i).adjoint.comp (W j)) (s.model.J z)))

omit [Fintype I] [DecidableEq I] [Nonempty I] in
include hd in
theorem reflected_inner (i j : I) (x y : s.ρ.GNS) :
    ⟪x,π₀ (d i j) y⟫_ℂ = ⟪W j (s.model.J y),W i (s.model.J x)⟫_ℂ := by
  rw [hd,conjugation_inner,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
include hd in
theorem reflected_star (i j : I) : star (d i j) = d j i := by
  apply s.equiv.injective
  apply Subtype.ext
  change (s.equiv (star (d i j))).val = (s.equiv (d j i)).val
  rw [s.equiv_apply,s.equiv_apply,map_star,ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (𝕜 := ℂ) (π₀ (d i j) y) x,
    reflected_inner s W d hd,reflected_inner s W d hd,inner_conj_symm]

omit [DecidableEq I] [Nonempty I] in
include hd in
theorem reflected_positive (a : I → vnData M) :
    0 ≤ ∑ i, ∑ j, s.ρ (star (a i) * d i j * a j) := by
  let v (i : I) := W i (s.model.J (π₀ (a i) Ω))
  have he (i j : I) : s.ρ (star (a i) * d i j * a j) = ⟪v j,v i⟫_ℂ := by
    rw [mul_assoc,← cyclic_pair (M := vnData M),map_mul,ContinuousLinearMap.mul_apply]
    exact reflected_inner s W d hd i j _ _
  simp only [he,← sum_inner,← inner_sum]
  rw [inner_self_eq_norm_sq_to_K]
  positivity
end
end Entropy
