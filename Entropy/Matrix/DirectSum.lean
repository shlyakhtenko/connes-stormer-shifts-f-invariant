import Entropy.Matrix.Retract

namespace Entropy
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
  (d : α → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]

local instance dsCStar (δ : Type) [Fintype δ] [DecidableEq δ] :
    CStarAlgebra (Matrix δ δ ℂ) := (fullMatrix δ).algebra

local instance dsPiCStar : CStarAlgebra (∀ a, Matrix (d a) (d a) ℂ) := {}

local instance dsOrder : StarOrderedRing (∀ a, Matrix (d a) (d a) ℂ) := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z a
    exact add_le_add_right (h a) _
  intro x
  constructor
  · intro hx
    choose s hs using fun a => star_factor (show 0 ≤ x a from hx a)
    exact ⟨s,funext hs⟩
  · rintro ⟨s,rfl⟩ a
    exact star_mul_self_nonneg (s a)

abbrev sumAlgebra : AlgebraData where
  carrier := ∀ a, Matrix (d a) (d a) ℂ
  algebra := {}
  order := inferInstance
  starOrder := inferInstance

def blockEmbed : (sumAlgebra d).carrier →⋆ₐ[ℂ] Matrix (Σ a, d a) (Σ a, d a) ℂ where
  toFun X := blockDiagonal' X
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp
  map_mul' := fun X Y => blockDiagonal'_mul X Y
  commutes' := by intro z; simp [Algebra.algebraMap_eq_smul_one]
  map_star' := fun X => (blockDiagonal'_conjTranspose X).symm

def blockCompress (a : α) : Matrix (Σ b, d b) (Σ b, d b) ℂ →ₗ[ℂ] Matrix (d a) (d a) ℂ where
  toFun X := X.submatrix (Sigma.mk a) (Sigma.mk a)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def extractBlocks : Matrix (Σ b, d b) (Σ b, d b) ℂ →ₗ[ℂ] (sumAlgebra d).carrier where
  toFun X a := blockCompress d a X
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem compress_kraus (a : α) :
    blockCompress d a = krausMap (fun _ : Unit =>
      (1 : Matrix (Σ b, d b) (Σ b, d b) ℂ).submatrix id (Sigma.mk a)) := by
  apply LinearMap.ext
  intro X
  ext i j
  simp [krausMap,blockCompress,Matrix.mul_apply,Matrix.one_apply]

variable [∀ a, Nonempty (d a)]

theorem extract_positive (n : ℕ)
    (X : CStarMatrix (Fin n) (Fin n) (fullMatrix (Σ b, d b)).carrier) (hx : 0 ≤ X) :
    0 ≤ X.map (extractBlocks d) := by
  have hp (a : α) : 0 ≤ X.map (blockCompress d a) := by
    rw [compress_kraus]
    exact kraus_positive _ n X hx
  choose B hB using fun a => star_factor (hp a)
  let N : CStarMatrix (Fin n) (Fin n) (sumAlgebra d).carrier :=
    CStarMatrix.ofMatrix (Matrix.of fun i j a => B a i j)
  suffices e : X.map (extractBlocks d) = star N * N by
    rw [e]
    exact star_mul_self_nonneg _
  apply CStarMatrix.ext
  intro i j
  funext a
  change (X.map (blockCompress d a)) i j = _
  rw [hB a,CStarMatrix.mul_apply,CStarMatrix.mul_apply]
  simp only [CStarMatrix.star_apply,Finset.sum_apply]
  rfl

def sumRetract : MatrixRetract (sumAlgebra d) (Σ a, d a) where
  project := {
    cp := { toLinearMap := extractBlocks d, map_cstarMatrix_nonneg' := extract_positive d }
    unital := by
      funext a
      ext i j
      change (1 : Matrix (Σ b, d b) (Σ b, d b) ℂ) ⟨a,i⟩ ⟨a,j⟩ =
        (1 : Matrix (d a) (d a) ℂ) i j
      simp [Matrix.one_apply] }
  embed := homChannel (blockEmbed d)
  retract := by
    intro x
    funext a
    ext i j
    exact Matrix.blockDiagonal'_apply_eq x a i j

end
end Entropy
