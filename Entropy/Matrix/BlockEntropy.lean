import Entropy.Matrix.DirectSum
import Entropy.Matrix.Symmetry

namespace Entropy
open Matrix
noncomputable section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (d : α → Type) (e : β → Type)
  [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
  [∀ b, Fintype (e b)] [∀ b, DecidableEq (e b)] [∀ b, Nonempty (e b)]

theorem project_off_block (i j : Σ a, d a) (h : i.1 ≠ j.1) :
    (sumRetract d).project (single i j 1) = 0 := by
  funext a
  ext x y
  change (single i j (1 : ℂ)) (Sigma.mk a x) (Sigma.mk a y) = 0
  rw [single_apply,if_neg]
  rintro ⟨rfl,rfl⟩
  exact h rfl

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H)
  (u : Channel (sumAlgebra d) M) (v : Channel (sumAlgebra e) M)
  [Nonempty α] [Nonempty β]

local instance nonemptyTotal {ι : Type} [Nonempty ι] {f : ι → Type}
    [∀ i, Nonempty (f i)] : Nonempty (Σ i, f i) :=
  ⟨⟨Classical.arbitrary ι,Classical.arbitrary _⟩⟩

def sumJoint := jointDensity p (u.comp (sumRetract d).project) (v.comp (sumRetract e).project)

theorem joint_off_block (i j : (Σ a, d a) × (Σ b, e b))
    (h : (i.1.1,i.2.1) ≠ (j.1.1,j.2.1)) :
    (sumJoint d e p u v).matrix i j = 0 := by
  change p.form (u ((sumRetract d).project (single j.1 i.1 1)))
    (v ((sumRetract e).project (single i.2 j.2 1))) = 0
  by_cases h₁ : i.1.1 = j.1.1
  · have h₂ : i.2.1 ≠ j.2.1 := fun t => h (Prod.ext h₁ t)
    rw [project_off_block e _ _ h₂,map_zero,map_zero]
  · rw [project_off_block d _ _ (Ne.symm h₁),map_zero,map_zero]
    rfl

def sumCoordinates : (Σ t : α × β, d t.1 × e t.2) ≃ (Σ a, d a) × (Σ b, e b) where
  toFun i := (⟨i.1.1,i.2.1⟩,⟨i.1.2,i.2.2⟩)
  invFun i := ⟨(i.1.1,i.2.1),i.1.2,i.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def jointBlocks (t : α × β) : Matrix (d t.1 × e t.2) (d t.1 × e t.2) ℂ :=
  (sumJoint d e p u v).matrix.submatrix
    (fun i => sumCoordinates d e ⟨t,i⟩) (fun i => sumCoordinates d e ⟨t,i⟩)

theorem joint_block_diagonal :
    (relabel (sumCoordinates d e) (sumJoint d e p u v)).matrix =
      blockDiagonal' (jointBlocks d e p u v) := by
  ext ⟨t,i⟩ ⟨s,j⟩
  by_cases h : t = s
  · subst s
    rw [blockDiagonal'_apply_eq]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    exact joint_off_block d e p u v _ _ h

open Unitary
open scoped ComplexOrder

omit [Nonempty α] [∀ a, Nonempty (d a)] in
theorem entropy_blocks (ρ : Density (Σ a, d a)) (B : ∀ a, Matrix (d a) (d a) ℂ)
    (h : ρ.matrix = blockDiagonal' B) (hp : ∀ a, (B a).PosSemidef) :
    vonEntropy ρ = ∑ a, spectralSum (hp a).isHermitian.eigenvalues := by
  let q := fun a => (hp a).isHermitian.eigenvalues
  let W := fun a => (hp a).isHermitian.eigenvectorUnitary
  let U := fun a => (W a).val
  let V := fun a => star (U a)
  let D := fun a => diagonal (fun i => (q a i : ℂ))
  have he : B = fun a => U a * D a * V a := by
    funext a
    have he' := (hp a).isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply] at he'
    exact he'
  have hv : (fun a => V a * U a) = 1 := by
    funext a
    exact (W a).property.1
  have hc : ρ.matrix.charpoly =
      (diagonal (fun i : Σ a, d a => (q i.1 i.2 : ℂ))).charpoly := by
    rw [h,he,blockDiagonal'_mul,blockDiagonal'_mul,charpoly_mul_comm,
      ← Matrix.mul_assoc,← blockDiagonal'_mul,hv,blockDiagonal'_one,one_mul]
    simp only [D,blockDiagonal'_diagonal]
  rw [entropy_of_charpoly ρ (fun i => q i.1 i.2) hc]
  unfold spectralSum
  rw [Fintype.sum_sigma]

theorem joint_block_positive (t : α × β) : (jointBlocks d e p u v t).PosSemidef :=
  (sumJoint d e p u v).positive.submatrix _

theorem joint_block_entropy :
    vonEntropy (sumJoint d e p u v) =
      ∑ t, spectralSum (joint_block_positive d e p u v t).isHermitian.eigenvalues := by
  rw [← relabel_entropy (sumCoordinates d e)]
  exact entropy_blocks (fun t : α × β => d t.1 × e t.2) _ _
    (joint_block_diagonal d e p u v) (joint_block_positive d e p u v)

end
end Entropy
