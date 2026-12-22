import Entropy.Matrix.TripleCyclic
import Entropy.Matrix.TripleSurjective

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)

variable (v : H)
local notation "p" => cyclicVector (M := vnData B) ψ
local notation "q" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ
local notation "η" => tripleVector B ψ φ v

theorem dominated_gns_separates (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (c : ℝ) (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c * (ψ (star a * a)).re)
    (b : vnData B) (eb : ψ.gnsStarAlgHom b p = 0) : b = 0 := by
  have hi := hd b
  rw [← cyclic_pair (M := vnData B) ψ,eb,inner_zero_right,Complex.zero_re,mul_zero] at hi
  have ez : b.val v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b.val v)])
  exact Subtype.ext (hs b.val b.property ez)

theorem triple_action_zero : tripleAction B ψ φ 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [triple_apply,pair_apply,map_zero,map_zero]
  rfl

theorem triple_separating {κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → H) (u : κ → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    (hu : ∀ a : vnData B, φ a = ∑ i, ⟪u i,a.val (u i)⟫_ℂ)
    (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (c d : ℝ) (hc : ∀ a : vnData B, ‖a.val v‖^2 ≤ c * (ψ (star a * a)).re)
    (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ d * (φ (star a * a)).re) :
    ∀ X ∈ finiteRows D (Fin 3), X η = 0 → X = 0 := by
  apply finite_rows_separating
  intro A hA he
  choose a ha using fun j => triple_action_surjective B ψ φ w u hw hu (hA j)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc] at he
  simp only [ha] at he
  have hz := (triple_eval B ψ φ v (a 0) (a 1) (a 2)).symm.trans he
  have h₀ : a 0 = 0 := Subtype.ext (hs _ (a 0).property
    (congrArg (fun x : T => x.ofLp.1.ofLp.1) hz))
  have h₁ := dominated_gns_separates B ψ v hs c hc (a 1)
    (congrArg (fun x : T => x.ofLp.1.ofLp.2) hz)
  have h₂ := dominated_gns_separates B φ v hs d hd (a 2)
    (congrArg (fun x : T => x.ofLp.2) hz)
  intro j
  have hj : a j = 0 := by fin_cases j <;> assumption
  rw [ha,hj,triple_action_zero]
end
end Entropy
