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

theorem state_centralizer_fixed (a : vnData M) (ha : IsSelfAdjoint a)
    (ht : ∀ b, s.ρ (b*a) = s.ρ (a*b)) :
    s.model.J (π₀ a Ω) = π₀ a Ω := by
  rw [s.model_J]
  apply polar_fixed
  · rw [← s.equiv_apply]
    exact real_orbit_mem N Ω ⟨s.equiv a,ha.map s.equiv⟩
  apply mem_symplComp_iff.mpr
  intro y hy
  refine closure_minimal (s := Set.range (realOrbitMap N Ω))
    (t := {w | (⟪w,π₀ a Ω⟫_ℂ).im = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hy
  rintro _ ⟨c,rfl⟩
  obtain ⟨b,hb⟩ := s.equiv.surjective c.val
  have hb' : s.equiv b = c.val := hb
  have he : star b = b := by
    apply (show Function.Injective s.equiv from s.equiv.injective)
    rw [map_star,hb',c.property.star_eq]
  change (⟪c.val.val Ω,π₀ a Ω⟫_ℂ).im = 0
  rw [← hb',s.equiv_apply]
  have h : ⟪π₀ b Ω,π₀ a Ω⟫_ℂ = ⟪π₀ a Ω,π₀ b Ω⟫_ℂ := by
    rw [cyclic_pair (M := vnData M),cyclic_pair (M := vnData M),he,ha.star_eq,ht]
  have hh := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (π₀ b Ω) (π₀ a Ω))
  rw [conj_im,← h] at hh
  linarith

theorem state_trace_J (ht : ∀ a b, s.ρ (a*b) = s.ρ (b*a)) (a : vnData M) :
    s.model.J (π₀ (star a) Ω) = π₀ a Ω := by
  have h (b : selfAdjoint (vnData M).carrier) :=
    state_centralizer_fixed s b.val b.property (fun c => ht c _)
  let u := realPart a
  let v := imaginaryPart a
  have he : u.val + I • v.val = a := realPart_add_I_smul_imaginaryPart a
  rw [← he,star_add,star_smul,u.property.star_eq,v.property.star_eq,map_add,map_add,
    map_smul,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_add,map_smulₛₗ,h u,h v]
  simp

theorem state_trace_pair (ht : ∀ a b, s.ρ (a*b) = s.ρ (b*a)) (a b : vnData M) :
    (modularPair s.model).form a b = s.ρ (a*b) := by
  rw [modular_formula,s.model_vector,s.model_act,s.model_act,state_trace_J s ht]
  have hh := s.vector_eq (a*b)
  rw [s.equiv_apply,map_mul] at hh
  exact hh

end
end Entropy
