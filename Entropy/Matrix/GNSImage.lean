import Entropy.Matrix.ResolventLift

namespace Entropy
open Complex VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ρ : (vnData M).carrier →ₚ[ℂ] ℂ)
  (w : vectorSpacePredual M) (hw : ∀ z : M.toStarSubalgebra, ρ z = w.val z)
  (hf : ∀ a : (vnData M).carrier, ρ (star a * a) = 0 → a = 0)
local notation "π₀" => ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀

include hw hf in
theorem gns_sa_lift (T : ρ.GNS →L[ℂ] ρ.GNS)
    (ht : T ∈ N) (hs : IsSelfAdjoint T) :
    ∃ b : (vnData M).carrier, π₀ b = T := by
  let c : ℝ := (‖T‖ + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have ht' : (c : ℂ) • T ∈ N := (N).toStarSubalgebra.smul_mem ht _
  have hs' : IsSelfAdjoint ((c : ℂ) • T) := by
    rw [Complex.coe_smul]
    exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint c) hs
  have hn : ‖(c : ℂ) • T‖ < 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    unfold c
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨b,hb⟩ := gns_resolvent_lift M ρ w hw _ ht' hs'
  obtain ⟨a,ha⟩ := small_resolvent_lift π₀ (gns_faithful M ρ hf) hs' hn hb
  refine ⟨(c : ℂ)⁻¹ • a,?_⟩
  rw [map_smul,ha,inv_smul_smul₀ (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 0)]

include hw hf in
theorem gns_bicommutant (T : ρ.GNS →L[ℂ] ρ.GNS) :
    T ∈ N ↔ ∃ a : (vnData M).carrier, π₀ a = T := by
  constructor
  · intro ht
    let z : (N).toStarSubalgebra := ⟨T,ht⟩
    have h (a : selfAdjoint (N).toStarSubalgebra) :=
      gns_sa_lift M ρ w hw hf a.val.val a.val.property (congrArg Subtype.val a.property.star_eq)
    obtain ⟨a,ha⟩ := h (realPart z)
    obtain ⟨b,hb⟩ := h (imaginaryPart z)
    refine ⟨a + I • b,?_⟩
    rw [map_add,map_smul,ha,hb]
    exact congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  · rintro ⟨a,rfl⟩
    exact normalClosure_contains (M := vnData M) π₀ a

include hw hf in
theorem gns_normal_equiv :
    ∃ e : (vnData M).carrier ≃⋆ₐ[ℂ] (N).toStarSubalgebra, ∀ a, (e a).val = π₀ a := by
  let f := normalInclusion (M := vnData M) π₀
  have hi : Function.Injective f := fun a b h =>
    gns_faithful M ρ hf (congrArg Subtype.val h)
  have hsur : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := (gns_bicommutant M ρ w hw hf _).mp b.property
    exact ⟨a,Subtype.ext ha⟩
  exact ⟨StarAlgEquiv.ofBijective f ⟨hi,hsur⟩,fun _ => rfl⟩

end
end Entropy
