import Entropy.Matrix.RelativeTomita

namespace Entropy
open ClosedSubmodule WithLp VonNeumannAlgebra MeasureTheory
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
  (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
  (hω : ∀ x : B.toStarSubalgebra, ω x.val = ψ x)

include hω in
theorem relative_core_cost (t : ℝ) (x : vnData B) :
    relativeCost v ω t x.val = ‖v - (relativeTomitaCore B v ψ x).fst‖^2 +
      t * ‖(relativeTomitaCore B v ψ x).snd‖^2 := by
  rw [relative_core_norm]
  erw [← hω]
  rfl

include hω in
theorem relative_inf_resolvent {t : ℝ} (ht : 0 < t) :
    relativeInf v B ω t = ‖v‖^2 - ⟪v,relativeResolvent B v ψ t v⟫_ℝ := by
  let G := relativeTomitaGraph B v ψ
  let F := fun z : WithLp 2 (H × ψ.GNS) => ‖v-z.fst‖^2 + t * ‖z.snd‖^2
  have hf : Continuous F := by
    have h₁ : Continuous (fun z : WithLp 2 (H × ψ.GNS) => z.fst) := WithLp.continuous_fst ..
    have h₂ : Continuous (fun z : WithLp 2 (H × ψ.GNS) => z.snd) := WithLp.continuous_snd ..
    unfold F
    fun_prop
  have hb : BddBelow (relativeCost v ω t '' (B : Set (H →L[ℂ] H))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    erw [relative_core_cost B v ψ ω hω t ⟨x,hx⟩]
    positivity
  apply le_antisymm
  · change relativeInf v B ω t ≤ ‖v‖^2 - ⟪v,graphResolvent G t v⟫_ℝ
    rw [← graph_cost_min G ht]
    refine closure_minimal (s := Set.range (relativeTomitaCore B v ψ))
      (t := {z | relativeInf v B ω t ≤ F z}) ?_ (isClosed_le continuous_const hf)
      (graph_resolvent_mem G t v)
    rintro _ ⟨x,rfl⟩
    exact (csInf_le hb ⟨x.val,x.property,rfl⟩).trans_eq (relative_core_cost B v ψ ω hω t x)
  refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  let a : vnData B := ⟨x,hx⟩
  erw [relative_core_cost B v ψ ω hω t a,graph_cost_split G ht v _ _ (relative_core_mem B v ψ a)]
  exact le_add_of_nonneg_right (by positivity)

end
end Entropy
