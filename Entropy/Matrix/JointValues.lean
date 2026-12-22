import Entropy.Matrix.CouplingGram
import Entropy.Matrix.Symmetry
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ
local notation "p" => modularPair s.model

open Matrix
def jointMarginalValue {A : AlgebraData} (f : I → I → A → ℂ) :=
  sInf {r : ℝ | ∃ σ : Density I, (∀ i j, σ.matrix i j = f j i 1) ∧ vonEntropy σ = r}

def jointTestValues {A : AlgebraData} (f : I → I → A → ℂ) : Set ℝ :=
  {r | ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
    (w : Channel (fullMatrix D) A) (σ : Density (I × D)),
    (∀ i j, σ.matrix i j = f j.1 i.1 (w (single i.2 j.2 1))) ∧ conditionalEntropy σ = r}

variable (u : Channel (fullMatrix I) (vnData M))
theorem joint_marginal_value :
    jointMarginalValue (A := vnData M) (jointEntries s u) = matrixSiteEntropy p u := by
  let σ := marginalA (jointDensity p u u)
  have he (i j : I) : σ.matrix i j = jointEntries s u j i 1 := by
    have e := pairing_left p u u (single j i 1)
    rw [trace_mul_single,modular_symmetry s.model] at e
    simpa [σ,jointEntries] using e
  unfold jointMarginalValue
  suffices {r : ℝ | ∃ τ : Density I, (∀ i j, τ.matrix i j = jointEntries s u j i 1) ∧
      vonEntropy τ = r} = {vonEntropy σ} by rw [this,csInf_singleton]; rfl
  ext r
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    have e : τ = σ := density_ext (Matrix.ext fun i j => (hτ i j).trans (he i j).symm)
    rw [e]
    exact Set.mem_singleton _
  rintro (rfl : r = _)
  exact ⟨σ,he,rfl⟩

theorem joint_test_values :
    jointTestValues (A := vnData M) (jointEntries s u) = matrixTestValues p u := by
  have h {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (w : Channel (fullMatrix D) (vnData M))
      (i j : I × D) : (jointDensity p u w).matrix i j =
        jointEntries s u j.1 i.1 (w (single i.2 j.2 1)) :=
    modular_symmetry s.model _ _
  ext r
  constructor
  · rintro ⟨D,a,b,c,w,σ,he,rfl⟩
    refine ⟨D,a,b,c,w,?_⟩
    congr 1
    apply density_ext
    exact Matrix.ext fun i j => (h w i j).trans (he i j).symm
  rintro ⟨D,a,b,c,w,rfl⟩
  exact ⟨D,a,b,c,w,_,h w,rfl⟩
end
end Entropy
