import Entropy.Matrix.Pinching
import Entropy.Matrix.Kraus
namespace Entropy
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
attribute [local instance] dsCStar
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (r : I → K)

def labelProjection (k : K) : Matrix I I ℂ :=
  diagonal fun i => if r i = k then 1 else 0

theorem pinch_kraus : pinch r = krausMap (labelProjection r) := by
  apply LinearMap.ext
  intro X
  ext i j
  change _ = (∑ k, (labelProjection r k)ᴴ * X * labelProjection r k) i j
  rw [Matrix.sum_apply,sum_eq_single (r i)]
  · have hr : r j = r i ↔ r i = r j := eq_comm
    by_cases h : r i = r j <;>
      simp [pinch_entry,labelProjection,diagonal_conjTranspose,Matrix.mul_diagonal,
        Matrix.diagonal_mul,hr,h]
  · intro k _ hk
    simp [labelProjection,diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Ne.symm hk]
  · simp

def labelPinching [Nonempty I] : MatrixChannel I I where
  cp := { toLinearMap := pinch r
          map_cstarMatrix_nonneg' := by
            intro n X hx
            rw [pinch_kraus]
            exact kraus_positive _ n X hx }
  unital := pinch_one r

end
end Entropy
