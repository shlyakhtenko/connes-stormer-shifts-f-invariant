import Entropy.Matrix.PolarWeighted
import Entropy.Matrix.StateModel

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Complex
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ

theorem state_eigen_J (a : vnData M) {c : ℝ} (hc : 0 < c)
    (ht : ∀ b, s.ρ (a*b) = ↑(c^2 : ℝ) * s.ρ (b*a)) :
    s.model.J (π₀ (star a) Ω) = c • π₀ a Ω := by
  rw [s.model_J]
  apply polar_weighted_exchange _ hc
  · rw [← ContinuousLinearMap.add_apply,← map_add,← s.equiv_apply]
    have ha : IsSelfAdjoint (a + star a) := by unfold IsSelfAdjoint; simp [add_comm]
    exact real_orbit_mem N Ω ⟨_,ha.map s.equiv⟩
  · rw [← ContinuousLinearMap.sub_apply,← map_sub,← ContinuousLinearMap.smul_apply,
      ← map_smul,← s.equiv_apply]
    have ha : IsSelfAdjoint (I • (a - star a)) := by
      unfold IsSelfAdjoint
      rw [star_smul,star_sub,star_star,Complex.star_def,conj_I,neg_smul,← smul_neg,neg_sub]
    exact real_orbit_mem N Ω ⟨_,ha.map s.equiv⟩
  intro y hy
  refine closure_minimal (s := Set.range (realOrbitMap N Ω))
    (t := {w | ⟪π₀ (star a) Ω,w⟫_ℂ = ↑(c^2 : ℝ) * ⟪w,π₀ a Ω⟫_ℂ})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hy
  rintro _ ⟨u,rfl⟩
  obtain ⟨b,hb⟩ := s.equiv.surjective u.val
  have hb' : s.equiv b = u.val := hb
  have he : star b = b := by
    apply (show Function.Injective s.equiv from s.equiv.injective)
    rw [map_star,hb',u.property.star_eq]
  change ⟪π₀ (star a) Ω,u.val.val Ω⟫_ℂ = ↑(c^2 : ℝ) * ⟪u.val.val Ω,π₀ a Ω⟫_ℂ
  rw [← hb',s.equiv_apply,cyclic_pair (M := vnData M),cyclic_pair (M := vnData M),
    star_star,he,ht]

theorem state_eigen_pair (a b : vnData M) {c : ℝ} (hc : 0 < c)
    (ht : ∀ z, s.ρ (b*z) = ↑(c^2 : ℝ) * s.ρ (z*b)) :
    (modularPair s.model).form a b = (c : ℂ) * s.ρ (a*b) := by
  rw [modular_formula,s.model_vector,s.model_act,s.model_act,state_eigen_J s b hc ht,
    ← Complex.coe_smul,map_smul,inner_smul_right]
  have hh := s.vector_eq (a*b)
  rw [s.equiv_apply,map_mul] at hh
  exact congrArg ((c : ℂ) * ·) hh

end
end Entropy
