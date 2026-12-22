import Entropy.Matrix.FactorPair

namespace Entropy
open VonNeumannAlgebra WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)
  (hf : ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
local notation "V" => PiLp 2 (fun _ : Bool => H)

include hf in
theorem factor_corner {p x : H →L[ℂ] H} (hp : p ∈ M) (hn : p ≠ 0)
    (hx : x ∈ M) (he : ∀ a ∈ M, x * a * p = p * a * x) :
    ∃ c : ℂ, x = c • p := by
  let D : Submodule ℂ V :=
    { carrier := {v | ∀ a ∈ M, x (a (v false)) = p (a (v true))}
      add_mem' := by
        intro v w hv hw a ha
        simp only [PiLp.add_apply,map_add,hv a ha,hw a ha]
      zero_mem' := by intro a _; simp
      smul_mem' := by
        intro c v hv a ha
        simp only [PiLp.smul_apply,map_smul,hv a ha] }
  have hd : IsClosed (D : Set V) := by
    change IsClosed {v : V | ∀ a ∈ M, x (a (v false)) = p (a (v true))}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  letI : CompleteSpace D := hd.completeSpace_coe
  have hs (b) (hb : b ∈ M ∨ b ∈ M.commutant) :
      Set.MapsTo (amplify b) (D : Set V) (D : Set V) := by
    intro v hv a ha
    change x (a (b (v false))) = p (a (b (v true)))
    rcases hb with hb|hb
    · exact hv (a*b) (M.mul_mem ha hb)
    have h (z) (hz : z ∈ M) (w : H) : z (b w) = b (z w) :=
      congrArg (fun f : H →L[ℂ] H => f w) (mem_commutant_iff.mp hb z hz)
    rw [h a ha,h a ha,h x hx,h p hp,hv a ha]
  obtain ⟨u,hu⟩ : ∃ u, p u ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  let v : V := toLp 2 (fun i : Bool => if i then x u else p u)
  have hv : v ∈ D := fun a ha => congrArg (fun f : H →L[ℂ] H => f u) (he a ha)
  refine ⟨(⟪p u,p u⟫_ℂ)⁻¹ * ⟪p u,x u⟫_ℂ,?_⟩
  apply ContinuousLinearMap.ext
  intro y
  let b := (innerSL ℂ (p u)).smulRight y
  have h := factor_pair M hf D hs b v hv
  have hh := h 1 M.one_mem
  change x (⟪p u,p u⟫_ℂ • y) = p (⟪p u,x u⟫_ℂ • y) at hh
  rw [map_smul,map_smul] at hh
  rw [ContinuousLinearMap.smul_apply,mul_smul,← hh,inv_smul_smul₀ (inner_self_ne_zero.mpr hu)]

end
end Entropy
