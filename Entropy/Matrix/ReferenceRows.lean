import Entropy.Matrix.PairAction
import Entropy.Matrix.TwoRowOrbit

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
local notation "Ω" => cyclicVector (M := vnData B) ψ
variable (v : H)
local notation "D" => pairAlgebra B ψ
local notation "F" => PiLp 2 (fun _ : Bool => WithLp 2 (H × ψ.GNS))


def referenceRows : PiLp 2 (fun _ : Bool => WithLp 2 (H × ψ.GNS)) :=
  toLp 2 (fun i => if i then toLp 2 (0,Ω) else toLp 2 (v,0))

local notation "η" => referenceRows B ψ v

theorem reference_eval (a b : vnData B) :
    pairAction B ψ a (η false) + pairAction B ψ b (η true) =
      toLp 2 (a.val v,ψ.gnsStarAlgHom b Ω) := by
  change toLp 2 (a.val v,ψ.gnsStarAlgHom a 0) + toLp 2 (b.val 0,ψ.gnsStarAlgHom b Ω) = _
  rw [map_zero,map_zero]
  apply WithLp.ofLp_injective
  simp

theorem reference_cyclic (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v)) :
    DenseRange (fun X : (twoRows D).toStarSubalgebra => X.val η) := by
  apply two_row_cyclic
  let S := Set.range (fun p : (D).toStarSubalgebra × (D).toStarSubalgebra =>
    p.1.val (η false) + p.2.val (η true))
  intro u
  change u ∈ closure S
  suffices ∀ x y, toLp 2 (x,y) ∈ closure S from this u.ofLp.1 u.ofLp.2
  intro x y
  refine hc.induction_on (p := fun z => toLp 2 (z,y) ∈ closure S) x
    (isClosed_closure.preimage (show Continuous (fun z : H => toLp 2 (z,y)) by fun_prop)) ?_
  intro a
  refine (cyclic_dense (M := vnData B) ψ).induction_on
    (p := fun z => toLp 2 (a.val v,z) ∈ closure S) y
    (isClosed_closure.preimage (show Continuous (fun z : ψ.GNS => toLp 2 (a.val v,z)) by fun_prop)) ?_
  intro b
  exact subset_closure (show toLp 2 (a.val v,ψ.gnsStarAlgHom b Ω) ∈ S from
    ⟨(⟨_,pair_action_mem B ψ a⟩,⟨_,pair_action_mem B ψ b⟩),reference_eval B ψ v a b⟩)

theorem reference_separating [Fintype ι] (w : ι → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (c : ℝ) (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c * (ψ (star a * a)).re) :
    ∀ X ∈ twoRows D, X η = 0 → X = 0 := by
  apply two_row_separating
  intro A ha C hb
  obtain ⟨a,rfl⟩ := pair_action_surjective B ψ w hw ha
  obtain ⟨b,rfl⟩ := pair_action_surjective B ψ w hw hb
  rw [reference_eval]
  intro h
  have ea : a.val v = 0 := congrArg (fun u : E => u.ofLp.1) h
  have eb : ψ.gnsStarAlgHom b Ω = 0 := congrArg (fun u : E => u.ofLp.2) h
  have hi := hd b
  rw [← cyclic_pair (M := vnData B) ψ,eb,inner_zero_right,Complex.zero_re,mul_zero] at hi
  have ez : b.val v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b.val v)])
  have hz (d : vnData B) (he : d.val v = 0) : pairAction B ψ d = 0 := by
    have e : d = 0 := Subtype.ext (hs d.val d.property he)
    rw [e]
    apply ContinuousLinearMap.ext
    intro u
    change toLp 2 ((0 : H →L[ℂ] H) u.ofLp.1,ψ.gnsStarAlgHom 0 u.ofLp.2) = 0
    rw [map_zero]
    rfl
  exact ⟨hz a ea,hz b ez⟩
end
end Entropy
