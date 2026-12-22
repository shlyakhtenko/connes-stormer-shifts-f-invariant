import Entropy.Matrix.ScaledBlockEntropy
namespace Entropy
open Matrix Finset Real
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem binary_block_entropy (ρ : Density K) (σ : Density I) (τ : Density J)
    (x : ℝ) (e : I ⊕ J ≃ K)
    (ha : ∀ i j, ρ.matrix (e (.inl i)) (e (.inl j)) = (x : ℂ) * σ.matrix i j)
    (hb : ∀ i j, ρ.matrix (e (.inr i)) (e (.inr j)) = ((1-x : ℝ) : ℂ) * τ.matrix i j)
    (hc : ∀ i j, ρ.matrix (e (.inl i)) (e (.inr j)) = 0)
    (hd : ∀ i j, ρ.matrix (e (.inr i)) (e (.inl j)) = 0) :
    vonEntropy ρ = negMulLog x + negMulLog (1-x) + x * vonEntropy σ + (1-x) * vonEntropy τ := by
  let d : Bool → Type := fun b => cond b J I
  letI : ∀ b, Fintype (d b) := Bool.rec (motive := fun b => Fintype (d b)) (inferInstance : Fintype I) (inferInstance : Fintype J)
  letI : ∀ b, DecidableEq (d b) := Bool.rec (motive := fun b => DecidableEq (d b)) (inferInstance : DecidableEq I) (inferInstance : DecidableEq J)
  let f : (Σ b, d b) ≃ I ⊕ J :=
    { toFun := fun z => match z with
        | ⟨false,i⟩ => .inl i
        | ⟨true,j⟩ => .inr j
      invFun := Sum.elim (fun i => ⟨false,i⟩) (fun j => ⟨true,j⟩)
      left_inv := by rintro ⟨b,i⟩; cases b <;> rfl
      right_inv := by intro i; cases i <;> rfl }
  let p : Bool → ℝ := fun b => cond b (1-x) x
  let s : ∀ b, Density (d b) := Bool.rec (motive := fun b => Density (d b)) σ τ
  have h := embedded_block_entropy d ρ (f.trans e).toEmbedding p s
    (fun _ j hj => (hj ((f.trans e).surjective j)).elim)
    (by intro a b hn; cases a <;> cases b; contradiction; exact hc; exact hd; contradiction)
    (by intro a; cases a; exact ha; exact hb)
  rw [h,spectralSum,Fintype.sum_bool,Fintype.sum_bool]
  change negMulLog (1-x) + negMulLog x + ((1-x)*vonEntropy τ + x*vonEntropy σ) = _
  ring
end
end Entropy
