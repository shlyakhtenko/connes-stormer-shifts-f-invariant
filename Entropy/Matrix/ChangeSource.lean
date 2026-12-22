import Entropy.Matrix.TriplePhase
import Entropy.Matrix.ModularEntryApply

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
local notation "Ω₁" => cyclicVector (M := vnData B) ψ
local notation "Ω₂" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ
local notation "η" => tripleVector B ψ φ v


local notation "M" => finiteRows D (Fin 3)
local notation "F" => PiLp 2 (fun _ : Fin 3 => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS))
theorem triple_change_source [Nontrivial H]
    (hsur : ∀ X ∈ D, ∃ a, X = tripleAction B ψ φ a)
    (hc : DenseRange (fun a : (M).toStarSubalgebra => a.val η))
    (hs : ∀ X ∈ M, X η = 0 → X = 0)
    (S : StandardSubspace E) (hS : S.toClosedSubmodule = relativeTomitaGraph B v ψ)
    (U : StandardSubspace G) (hU : U.toClosedSubmodule = relativeTomitaGraph B v φ)
    (t : ℝ) (a : vnData B)
    (ha : a.val = columnPhase U t * star (columnPhase S t)) :
    ⟪Ω₁,ψ.gnsStarAlgHom a Ω₁⟫_ℂ =
      ⟪oneSlot 2 (η 1),modularPhase (orbitStandard M η hc hs) t (oneSlot 2 (η 1))⟫_ℂ := by
  let W := orbitStandard M η hc hs
  obtain ⟨X,hx,he⟩ := modular_entry_apply D η hc hs t 2 1
  obtain ⟨b,rfl⟩ := hsur X hx
  have hg : conjugateGraph S.toClosedSubmodule := by
    rw [hS]
    exact fun _ _ => relative_graph_rotate B v ψ
  have hab : b = a := by
    apply Subtype.ext
    rw [ha,column_phase_star S hg]
    apply ContinuousLinearMap.ext
    intro x
    have h := he _ _ (triple_site_phase B ψ φ v hsur W rfl S hS (-t) x)
    rw [triple_joint_phase B ψ φ v hsur W rfl U hU,slot_apply,if_pos rfl] at h
    have hh := congrArg (fun y : T => y.ofLp.1.ofLp.1) h
    dsimp only at hh
    rw [triple_fst,pair_fst] at hh
    exact hh
  subst b
  have hy := he _ _ (triple_site_fixed B ψ φ v hc hs (-t))
  rw [finite_slot_pair_left,← hy,← site_row B ψ φ v]
  change _ = ⟪siteIncl B ψ φ Ω₁, siteIncl B ψ φ (ψ.gnsStarAlgHom a Ω₁)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,site_adjoint_eval]
  rfl
end
end Entropy
