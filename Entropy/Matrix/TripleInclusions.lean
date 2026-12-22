import Entropy.Matrix.TripleFixed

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


def originIncl : H →L[ℂ] T := firstColumn.comp firstColumn

theorem origin_adjoint_eval (y : T) :
    ContinuousLinearMap.adjoint (originIncl B ψ φ) y = y.ofLp.1.ofLp.1 := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪y,toLp 2 (toLp 2 (x,(0 : ψ.GNS)),(0 : φ.GNS))⟫_ℂ = _
  rw [prod_inner_apply]
  simp [prod_inner_apply]

theorem origin_row (a : vnData B) :
    originIncl B ψ φ (a.val v) = tripleAction B ψ φ a (η 0) := by
  rw [triple_apply,pair_apply]
  change _ = toLp 2 (toLp 2 (a.val v,ψ.gnsStarAlgHom a 0),φ.gnsStarAlgHom a 0)
  rw [map_zero,map_zero]
  rfl

theorem origin_test (a : vnData B) (k : Fin 3) :
    ContinuousLinearMap.adjoint (originIncl B ψ φ) (tripleAction B ψ φ a (η k)) =
      if k = 0 then a.val v else 0 := by
  rw [origin_adjoint_eval,triple_fst,pair_fst]
  fin_cases k <;> simp [tripleVector]

def siteIncl : ψ.GNS →L[ℂ] T := firstColumn.comp secondColumn

theorem site_adjoint_eval (y : T) :
    ContinuousLinearMap.adjoint (siteIncl B ψ φ) y = y.ofLp.1.ofLp.2 := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪y,toLp 2 (toLp 2 ((0 : H),x),(0 : φ.GNS))⟫_ℂ = _
  rw [prod_inner_apply]
  simp [prod_inner_apply]

theorem site_row (a : vnData B) :
    siteIncl B ψ φ (ψ.gnsStarAlgHom a Ω₁) = tripleAction B ψ φ a (η 1) := by
  rw [triple_apply,pair_apply]
  change _ = toLp 2 (toLp 2 (a.val 0,ψ.gnsStarAlgHom a Ω₁),φ.gnsStarAlgHom a 0)
  rw [map_zero,map_zero]
  rfl

theorem site_test (a : vnData B) (k : Fin 3) :
    ContinuousLinearMap.adjoint (siteIncl B ψ φ) (tripleAction B ψ φ a (η k)) =
      if k = 1 then ψ.gnsStarAlgHom a Ω₁ else 0 := by
  rw [site_adjoint_eval,triple_fst,pair_snd]
  fin_cases k <;> simp [tripleVector]

def jointIncl : φ.GNS →L[ℂ] T := secondColumn

theorem joint_adjoint_eval (y : T) :
    ContinuousLinearMap.adjoint (jointIncl B ψ φ) y = y.ofLp.2 := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪y,toLp 2 ((0 : E),x)⟫_ℂ = _
  rw [prod_inner_apply]
  simp

theorem joint_row (a : vnData B) :
    jointIncl B ψ φ (φ.gnsStarAlgHom a Ω₂) = tripleAction B ψ φ a (η 2) := by
  rw [triple_apply,pair_apply]
  change _ = toLp 2 (toLp 2 (a.val 0,ψ.gnsStarAlgHom a 0),φ.gnsStarAlgHom a Ω₂)
  rw [map_zero,map_zero]
  rfl

theorem joint_test (a : vnData B) (k : Fin 3) :
    ContinuousLinearMap.adjoint (jointIncl B ψ φ) (tripleAction B ψ φ a (η k)) =
      if k = 2 then φ.gnsStarAlgHom a Ω₂ else 0 := by
  rw [joint_adjoint_eval,triple_snd]
  fin_cases k <;> simp [tripleVector]

end
end Entropy
