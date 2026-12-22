import Entropy.Matrix.EigenAction

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

local notation "K" => PiLp 2 (fun _ : Bool => H)

def halfRelation (p : K) (z : H) : Prop :=
  ∀ (a : H →L[ℂ] H) (c : ℝ), 0 < c → stateEigen M ξ (c^2) a →
    ⟪a ξ,z⟫_ℂ = (Real.sqrt c : ℂ) * ⟪a ξ,p false⟫_ℂ ∧
    ⟪a ξ,p true⟫_ℂ = (Real.sqrt c : ℂ) * ⟪a ξ,z⟫_ℂ

theorem eigen_half {p : K} (hp : p ∈ Submodule.span ℂ (eigenPairs M ξ)) :
    ∃ z : H, halfRelation M ξ p z ∧
      ∀ (q : K) (w : H), halfRelation M ξ q w → ⟪z,w⟫_ℂ = ⟪p false,q true⟫_ℂ := by
  induction hp using Submodule.span_induction with
  | zero => exact ⟨0,by intro a c hc ha; simp,by intros; simp⟩
  | add p q _ _ h k =>
    obtain ⟨u,h₁,h₂⟩ := h
    obtain ⟨v,k₁,k₂⟩ := k
    refine ⟨u+v,?_,?_⟩
    · intro a c hc ha
      obtain ⟨hu,hu'⟩ := h₁ a c hc ha
      obtain ⟨hv,hv'⟩ := k₁ a c hc ha
      simp only [PiLp.add_apply,inner_add_right,hu',hv',hu,hv,mul_add,and_self]
    intro s w hw
    rw [PiLp.add_apply,inner_add_left,inner_add_left,h₂ s w hw,k₂ s w hw]
  | smul r p _ h =>
    obtain ⟨u,h₁,h₂⟩ := h
    refine ⟨r • u,?_,?_⟩
    · intro a c hc ha
      obtain ⟨hu,hu'⟩ := h₁ a c hc ha
      simp only [PiLp.smul_apply,inner_smul_right,hu',hu]
      constructor <;> ring
    intro s w hw
    rw [PiLp.smul_apply,inner_smul_left,inner_smul_left,h₂ s w hw]
  | mem p hp =>
    obtain ⟨b,d,hd,hb,rfl⟩ := hp
    refine ⟨(Real.sqrt d : ℂ) • b ξ,?_,?_⟩
    · intro a c hc ha
      have hsq : (Real.sqrt c : ℂ)^2 = c := by exact_mod_cast Real.sq_sqrt hc.le
      simp [graphPair,slot_apply]
      by_cases e : d^2 = c^2
      · have : d = c := by nlinarith
        subst d
        simp [← mul_assoc,← pow_two,hsq]
      simp [eigen_orthogonal ξ M ha hb e]
    intro s w hw
    simpa [graphPair,slot_apply,inner_smul_left] using (hw b d hd hb).2.symm

theorem eigen_graph_positive {p : K}
    (hp : p ∈ (Submodule.span ℂ (eigenPairs M ξ)).topologicalClosure) :
    0 ≤ (⟪p false,p true⟫_ℂ).re := by
  refine closure_minimal (s := (Submodule.span ℂ (eigenPairs M ξ) : Set K))
    (t := {z | 0 ≤ (⟪z false,z true⟫_ℂ).re}) ?_ (isClosed_le continuous_const (by fun_prop)) hp
  intro z hz
  obtain ⟨u,hu,h⟩ := eigen_half M ξ hz
  change 0 ≤ (⟪z false,z true⟫_ℂ).re
  rw [← h z u hu]
  exact (sq_nonneg ‖u‖).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) u)

theorem eigen_model_positive (m : ModularModel (vnData M) H) (hm : realizesEigenState M ξ m)
    {a : H →L[ℂ] H} (ha : a ∈ M) :
    0 ≤ (⟪a ξ,m.J (star a ξ)⟫_ℂ).re := by
  obtain ⟨rfl,hact,hd⟩ := hm
  have he (x : H →L[ℂ] H) (c : ℝ) (hc : 0 < c) (hx : stateEigen M m.ξ (c^2) x) :
      m.J (x m.ξ) = (c : ℂ)⁻¹ • star x m.ξ := by
    have h := spectral_conjugation m hact hd (inv_pos.mpr hc) (reciprocal_eigen M m.ξ hc hx)
    rwa [star_star,Complex.ofReal_inv] at h
  have h := (eigen_state_model_iff M m.ξ).mpr ⟨m,rfl,hact,hd⟩
  have hp := eigen_graph_positive M m.ξ (eigen_pair_mem M m.ξ m.J m.invol m.anti he h.2 ha)
  simpa [graphPair,slot_apply] using hp

end
end Entropy
