import Entropy.Matrix.StateCenterIso
import Entropy.Matrix.ScalarCenter
import Entropy.Matrix.CentralizerLocal

namespace Entropy
open MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {M Z : AlgebraData} {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (p : VectorPairing M H) (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  (q : VectorPairing Z K) (d : StrongDual ℂ Y ≃ₗᵢ[ℂ] Z)
  (β : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z))


omit [CompleteSpace X] [CompleteSpace Y] in
theorem scalar_iso_normal (θ : M ≃⋆ₐ[ℂ] Z)
    (hs : ∀ a : M, ∃ c : ℂ, a = c • (1 : M))
    (hn : ∃ x : X, ∀ a : M, p.form 1 a = e.symm a x) (y : Y) :
    ∃ x : X, ∀ a : M, d.symm (θ a) y = e.symm a x := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨d.symm 1 y • x,fun a => ?_⟩
  obtain ⟨c,rfl⟩ := hs a
  have h : e.symm 1 x = 1 := (hx 1).symm.trans p.unit
  simp [h,mul_comm]

theorem scalar_action_compare
    (hs : ∀ a : M, ∃ c : ℂ, a = c • (1 : M))
    (ht : ∀ b : Z, ∃ c : ℂ, b = c • (1 : Z))
    (hn : ∃ x : X, ∀ a : M, p.form 1 a = e.symm a x)
    (hk : ∃ y : Y, ∀ b : Z, q.form 1 b = d.symm b y) :
    actionValue p e α = actionValue q d β := by
  let f : M →⋆ₐ[ℂ] Z := scalarInclusion p hs
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨c,rfl⟩ := hs a
      obtain ⟨v,rfl⟩ := hs b
      have h := congrArg (q.form 1) hab
      simp [q.unit] at h
      rw [h]
    · intro b
      obtain ⟨c,rfl⟩ := ht b
      exact ⟨c • 1,by rw [map_smul,map_one]⟩
  let θ := StarAlgEquiv.ofBijective f hbij
  refine conjugate_action_value θ ?_ (scalar_iso_normal p e d θ hs hn)
    (scalar_iso_normal q d e θ.symm ht hk) ?_
  · intro g a
    obtain ⟨c,rfl⟩ := hs a
    simp
  · intro a b
    obtain ⟨c,rfl⟩ := hs a
    obtain ⟨v,rfl⟩ := hs b
    simp [p.unit,q.unit]

attribute [local instance] labelShift
theorem scalar_action_zero
    (hs : ∀ a : M, ∃ c : ℂ, a = c • (1 : M))
    (hn : ∃ x : X, ∀ a : M, p.form 1 a = e.symm a x) :
    actionValue p e α = some ((0:ℝ) : EReal) := by
  let μ := labelMeasure pointLaw ι
  exact (scalar_action_compare p e α (probabilityPair μ) (functionPredual μ)
    (inducedAction (label_preserving (ι := ι) pointLaw)) hs (singleton_scalars μ) hn
    (modular_normal (multiplicationModel (boundedFunctions μ)) _ function_normal 1)).trans
    (point_value ι)

attribute [local instance] vpGroup vpSpace
variable [CompleteSpace H] {V : VonNeumannAlgebra H}
    (s : FaithfulNormalState V)
    (σ : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))

theorem factor_state_value
    (hc : ∀ a : vnData V, (∀ b : vnData V, Commute a b) → ∃ c : ℂ, a = c • (1 : vnData V)) :
    stateLeftRight s σ = normalizeCenter
      (actionValue (modularPair s.model) (concretePredual V) σ) (some ((0:ℝ) : EReal)) := by
  unfold stateLeftRight normalizedActionValue
  have he (z : vnData (vnCenter V)) : ∃ c : ℂ, z = c • (1 : vnData (vnCenter V)) := by
    obtain ⟨c,h⟩ := hc _ ((center_embedding_range V _).mp ⟨z,rfl⟩)
    exact ⟨c,center_embedding_injective V (by rw [map_smul,map_one]; exact h)⟩
  have hn := modular_normal s.model (concretePredual V) s.model_normal
  obtain ⟨x,hx⟩ := hn 1
  obtain ⟨y,hy⟩ := center_normal V x
  have h (z : vnData (vnCenter V)) :
      (modularPair (stateCenterModel s)).form 1 z = (concretePredual (vnCenter V)).symm z y := by
    unfold stateCenterModel
    rw [restrict_modular_form,map_one]
    exact (hx _).trans (hy z)
  rw [scalar_action_zero (modularPair (stateCenterModel s)) (concretePredual (vnCenter V)) (centerAction V σ) he ⟨y,h⟩]

end
end Entropy
