import Entropy.Matrix.StateCenter
import Entropy.Matrix.StateTrace

namespace Entropy
open VonNeumannAlgebra Complex
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
local notation "Z" => vnData (vnCenter M)
local notation "e" => centerEmbedding M
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "Ω" => cyclicVector (M := vnData M) s.ρ

def centerState : FaithfulNormalState (vnCenter M) where
  ρ := {
    toLinearMap := s.ρ.toLinearMap.comp (e).toAlgHom.toLinearMap
    monotone' := by
      intro a b hab
      change s.ρ (e a) ≤ s.ρ (e b)
      apply s.ρ.monotone
      rw [← sub_nonneg,← map_sub]
      obtain ⟨x,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
      rw [hx,map_mul,map_star]
      exact star_mul_self_nonneg _ }
  unit := by change s.ρ (e 1) = 1; rw [map_one,s.unit]
  faithful := by
    intro a ha
    change s.ρ (e (star a * a)) = 0 at ha
    rw [map_mul,map_star] at ha
    exact center_embedding_injective M ((s.faithful _ ha).trans (map_zero _).symm)
  normal := by
    obtain ⟨w,hw⟩ := s.normal
    obtain ⟨v,hv⟩ := center_normal M w
    exact ⟨v,fun a => (hw (e a)).trans (hv a)⟩

theorem state_center_J (a : Z) :
    s.model.J (π₀ (star (e a)) Ω) = π₀ (e a) Ω := by
  have h (b : selfAdjoint (Z).carrier) : s.model.J (π₀ (e b.val) Ω) = π₀ (e b.val) Ω := by
    apply state_centralizer_fixed s _ (b.property.map (e))
    intro c
    exact congrArg s.ρ (((center_embedding_range M _).mp ⟨b.val,rfl⟩ c).symm.eq)
  let u := realPart a
  let v := imaginaryPart a
  have he : u.val + I • v.val = a := realPart_add_I_smul_imaginaryPart a
  rw [← he,← map_star,star_add,star_smul,u.property.star_eq,v.property.star_eq,
    map_add,map_add,map_smul,map_smul,map_add,map_add,map_smul,map_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_add,map_smulₛₗ,h u,h v]
  simp

theorem state_center_pairing (a b : Z) :
    (modularPair (stateCenterModel s)).form a b =
    (modularPair (centerState s).model).form a b := by
  have ht (x y : Z) : x*y = y*x := by
    apply center_embedding_injective M
    rw [map_mul,map_mul]
    exact (center_embedding_range M _).mp ⟨x,rfl⟩ (e y)
  rw [state_trace_pair _ (fun x y => congrArg (centerState s).ρ (ht x y))]
  unfold stateCenterModel
  rw [restrict_modular_form,modular_formula,s.model_vector,s.model_act,s.model_act,state_center_J]
  have hh := s.vector_eq (e (a*b))
  rw [s.equiv_apply,map_mul,map_mul] at hh
  exact hh

end
end Entropy
