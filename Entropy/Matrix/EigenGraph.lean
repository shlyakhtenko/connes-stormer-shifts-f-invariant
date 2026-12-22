import Entropy.Matrix.CoreConjugacy

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

def eigenVectors : Set H :=
  {v | ∃ (a : H →L[ℂ] H) (c : ℝ), 0 < c ∧ stateEigen M ξ (c^2) a ∧ v = a ξ}

inductive EigenGraph : H → H → Prop
  | base (a : H →L[ℂ] H) (c : ℝ) (hc : 0 < c) (ha : stateEigen M ξ (c^2) a) :
      EigenGraph (a ξ) ((c : ℂ)⁻¹ • star a ξ)
  | zero : EigenGraph 0 0
  | add {x y u v} : EigenGraph x y → EigenGraph u v → EigenGraph (x+u) (y+v)
  | smul (r : ℂ) {x y} : EigenGraph x y → EigenGraph (r • x) (star r • y)

theorem reciprocal_eigen {a : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (ha : stateEigen M ξ (c^2) a) : stateEigen M ξ (c⁻¹^2) (star a) := by
  refine ⟨M.toStarSubalgebra.star_mem' ha.1,fun b hb => ?_⟩
  rw [eigen_adjoint M ξ ha b hb,inv_pow,Complex.ofReal_inv,inv_mul_cancel_left₀]
  exact_mod_cast pow_ne_zero 2 hc.ne'

theorem eigen_graph_flip {x y : H} (h : EigenGraph M ξ x y) : EigenGraph M ξ y x := by
  induction h with
  | base a c hc ha =>
    have e := EigenGraph.smul ((c : ℂ)⁻¹)
      (EigenGraph.base _ _ (inv_pos.mpr hc) (reciprocal_eigen M ξ hc ha))
    rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_inv,inv_inv,
      star_star,inv_smul_smul₀ (by exact_mod_cast hc.ne')] at e
    exact e
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | smul r _ hx => simpa using EigenGraph.smul (star r) hx

theorem eigen_graph_inner {x y u v : H} (h : EigenGraph M ξ x y) (k : EigenGraph M ξ u v) :
    ⟪y,v⟫_ℂ = ⟪u,x⟫_ℂ := by
  induction h with
  | zero => simp
  | add _ _ hx hy => rw [inner_add_left,inner_add_right,hx,hy]
  | smul r _ hx => simp [hx,mul_comm]
  | base a c hc ha =>
    induction k with
    | zero => simp
    | add _ _ hx hy => rw [inner_add_right,inner_add_left,hx,hy]
    | smul r _ hx => simp [hx,mul_comm]
    | base b d hd hb =>
      have he := ha.2 (star b) (M.toStarSubalgebra.star_mem' hb.1)
      change ⟪ξ,a (star b ξ)⟫_ℂ = _ * ⟪ξ,star b (a ξ)⟫_ℂ at he
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint] at he
      rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,he]
      by_cases h : c^2 = d^2
      · have : d = c := by nlinarith
        have hne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
        rw [this,Complex.ofReal_pow]
        field_simp
      simp [eigen_orthogonal ξ M hb ha h]

theorem eigen_conjugation (hd : Dense (Submodule.span ℂ (eigenVectors M ξ) : Set H)) :
    ∃ J : H →ₗ⋆[ℂ] H, J ξ = ξ ∧ (∀ x, J (J x) = x) ∧
      (∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ) ∧
      ∀ (a : H →L[ℂ] H) (c : ℝ), 0 < c → stateEigen M ξ (c^2) a →
        J (a ξ) = (c : ℂ)⁻¹ • star a ξ := by
  have h : Dense {x | ∃ y, EigenGraph M ξ x y} := by
    refine Dense.mono ?_ hd
    intro x hx
    change ∃ y, EigenGraph M ξ x y
    induction hx using Submodule.span_induction with
    | zero => exact ⟨_,.zero⟩
    | mem x hx =>
      obtain ⟨a,c,hc,ha,rfl⟩ := hx
      exact ⟨_,.base a c hc ha⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨_,h₁⟩ := hx
      obtain ⟨_,h₂⟩ := hy
      exact ⟨_,.add h₁ h₂⟩
    | smul r _ _ hx =>
      obtain ⟨_,h₁⟩ := hx
      exact ⟨_,.smul r h₁⟩
  obtain ⟨J,hj,hi,ha⟩ := extend_conjugation _ h (fun _ _ => eigen_graph_flip M ξ)
    (fun _ _ _ _ => eigen_graph_inner M ξ)
  refine ⟨J,?_,hi,ha,fun a c hc he => hj _ _ (.base a c hc he)⟩
  have he : stateEigen M ξ ((1:ℝ)^2) 1 := ⟨M.one_mem,by intro b _; simp⟩
  simpa using hj _ _ (.base 1 1 one_pos he)

end
end Entropy
