import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Entropy.Matrix.Average

namespace Entropy
open Filter Topology
open scoped CStarAlgebra InnerProductSpace
noncomputable section
variable {M N : AlgebraData}

theorem channel_contraction (u : Channel M N) (x : M) : ‖u x‖ ≤ ‖x‖ := by
  rcases subsingleton_or_nontrivial N.carrier with h|h
  · rw [Subsingleton.elim (u x) 0,norm_zero]
    exact norm_nonneg _
  let p : M →ₚ[ℂ] N := u.cp
  have h₁ := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (star_mul_self_nonneg _) (channel_schwarz u x)
  have h₂ := p.norm_apply_le_of_nonneg (star x * x) (star_mul_self_nonneg _)
  have e : p 1 = 1 := u.unital
  rw [e,norm_one,one_mul,CStarRing.norm_star_mul_self] at h₂
  rw [CStarRing.norm_star_mul_self] at h₁
  have hh : ‖u x‖ * ‖u x‖ ≤ ‖x‖ * ‖x‖ := h₁.trans h₂
  nlinarith [norm_nonneg x,norm_nonneg (u x)]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) {G : Type}

theorem average_tendsto (E : Finset G → Channel M M)
    (hd : Dense {w : X | ∀ᶠ A in atTop, ∀ x : M, e.symm (E A x) w = e.symm x w})
    (x : M) (w : X) :
    Tendsto (fun A => e.symm (E A x) w) atTop (𝓝 (e.symm x w)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos : 0 < 2 * ‖x‖ + 1 := by positivity
  obtain ⟨v,hvw,hv⟩ := Metric.dense_iff.mp hd w (ε / (2 * ‖x‖ + 1)) (by positivity)
  rw [Metric.mem_ball,dist_comm] at hvw
  change ∀ᶠ A in atTop, ∀ y : M, e.symm (E A y) v = e.symm y v at hv
  filter_upwards [hv] with A hA
  have h (z : M) : dist (e.symm z w) (e.symm z v) ≤ ‖z‖ * dist w v := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    simpa using (e.symm z).le_opNorm (w - v)
  have he := dist_triangle (e.symm (E A x) w) (e.symm (E A x) v) (e.symm x w)
  rw [hA,dist_comm (e.symm x v)] at he
  have h₁ := (h (E A x)).trans (mul_le_mul_of_nonneg_right (channel_contraction _ _) dist_nonneg)
  rw [hA] at h₁
  nlinarith [h x,(lt_div_iff₀ hpos).mp hvw,dist_nonneg (x := w) (y := v)]

def fixedTests (E : Finset G → Channel M M) : Submodule ℂ X where
  carrier := {w | ∀ᶠ A in atTop, ∀ x : M, e.symm (E A x) w = e.symm x w}
  zero_mem' := by exact Eventually.of_forall fun _ _ => by simp
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha,hb] with A h₁ h₂
    intro x
    rw [map_add,map_add,h₁,h₂]
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with A h
    intro x
    rw [map_smul,map_smul,h]

theorem fixedTests_dense (E : Finset G → Channel M M)
    (sep : ∀ x : M, (∀ w ∈ fixedTests e E, e.symm x w = 0) → x = 0) :
    Dense (fixedTests e E : Set X) := by
  let S := (fixedTests e E).topologicalClosure
  haveI hs : IsClosed (S : Set X) := Submodule.isClosed_topologicalClosure _
  intro w
  by_contra hw
  have hw' : S.mkQL w ≠ 0 := fun h => hw ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ (S.mkQL w) (norm_ne_zero_iff.mpr hw')
  let l : StrongDual ℂ X := g.comp S.mkQL
  have hz : e l = 0 := by
    apply sep
    intro v hv
    rw [e.symm_apply_apply]
    have hv' : S.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      ((fixedTests e E).le_topologicalClosure hv)
    change g (S.mkQL v) = 0
    rw [hv',map_zero]
  have hl : l = 0 := e.injective (hz.trans (map_zero e).symm)
  have he : g (S.mkQL w) = 0 := congrArg (fun f : StrongDual ℂ X => f w) hl
  rw [hg] at he
  exact hw' (norm_eq_zero.mp (by simpa using he))

theorem generating_of_separation [CompleteSpace X] [Group G] {T : AlgebraData}
    (S : TensorSystem G T) (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M)
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (E : ∀ U, Channel M (S.block U).toAlgebraData)
    (sep : ∀ x : M, (∀ w ∈ fixedTests e (fun A => (restrictChannel S φ A).comp (E A)),
      e.symm x w = 0) → x = 0) : Generating e S α φ := by
  let Q := fun A => (restrictChannel S φ A).comp (E A)
  exact generating_of_approximation e S α φ he E
    (average_tendsto e Q (fixedTests_dense e Q sep))

end
end Entropy
