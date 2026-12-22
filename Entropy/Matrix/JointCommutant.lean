import Entropy.Matrix.StateModel
import Entropy.Matrix.BoundedCommutant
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

variable (T : s.ρ.GNS →L[ℂ] s.ρ.GNS)

theorem joint_commutant (f : vnData M → ℂ)
    (hf : ∀ x y, ⟪π₀ x Ω,T (π₀ y Ω)⟫_ℂ = f (star x * y)) :
    T ∈ (N).commutant := by
  apply mem_commutant_iff.mpr
  intro b hb
  obtain ⟨a,ha⟩ := s.equiv.surjective ⟨b,hb⟩
  have e : π₀ a = b := (s.equiv_apply a).symm.trans (congrArg Subtype.val ha)
  rw [← e]
  apply ContinuousLinearMap.ext
  intro z
  have hd := cyclic_dense (M := vnData M) s.ρ
  refine hd.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  apply ext_inner_left ℂ
  intro u
  refine hd.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  change ⟪π₀ x Ω,π₀ a (T (π₀ y Ω))⟫_ℂ = ⟪π₀ x Ω,T (π₀ a (π₀ y Ω))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← ContinuousLinearMap.mul_apply,← map_mul,← ContinuousLinearMap.mul_apply (π₀ a) (π₀ y),
    ← map_mul,hf,hf,star_mul,star_star,mul_assoc]

theorem joint_reflection (ht : T ∈ (N).commutant) :
    ∃ a : vnData M, ∀ z, π₀ a z = s.model.J (T (s.model.J z)) := by
  letI := s.nontrivial
  let S := orbitStandard N Ω s.cyclic s.separating
  have he (x : s.ρ.GNS →L[ℂ] s.ρ.GNS) (z : s.ρ.GNS) :
      polarMirror S x z = s.model.J (x (s.model.J z)) := by rw [s.model_J]; rfl
  have hm : polarMirror S T ∈ N := by
    apply (bounded_tomita_commutant N Ω s.cyclic s.separating _).mp
    have hi : polarMirror S (polarMirror S T) = T := by
      apply ContinuousLinearMap.ext
      intro z
      rw [he,he,s.model.invol,s.model.invol]
    rwa [hi]
  obtain ⟨a,ha⟩ := s.equiv.surjective ⟨_,hm⟩
  refine ⟨a,fun z => ?_⟩
  rw [show π₀ a = polarMirror S T from (s.equiv_apply a).symm.trans (congrArg Subtype.val ha)]
  exact he T z
theorem joint_separates (a b : vnData M) (h : ∀ x, (p).form x a = (p).form x b) : a = b := by
  have he : s.model.J (π₀ (star a) Ω) = s.model.J (π₀ (star b) Ω) := by
    apply ext_inner_left ℂ
    intro u
    refine (cyclic_dense (M := vnData M) s.ρ).induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    have e := h (star x)
    simp only [modular_formula,s.model_act,s.model_vector,map_star,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at e
    simpa only [map_star,ContinuousLinearMap.star_eq_adjoint] using e
  have e := congrArg s.model.J he
  rw [s.model.invol,s.model.invol] at e
  apply star_injective
  apply sub_eq_zero.mp
  apply gns_separating M s.ρ s.faithful
  rw [map_sub,ContinuousLinearMap.sub_apply,e,sub_self]

end
end Entropy
