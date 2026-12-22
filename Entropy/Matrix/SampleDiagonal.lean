import Entropy.Matrix.LabelEvents
import Entropy.Matrix.Partition

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def diagonalPartition (r : I → K) : LabelPartition K (fullMatrix I) where
  atom := labelProjection r
  total := by
    change ∑ t, labelProjection r t = 1
    ext i j
    by_cases h : i = j
    · subst j; simp [Matrix.sum_apply,labelProjection]
    · simp [Matrix.sum_apply,labelProjection,h]
  ortho := by
    intro a b
    change labelProjection r a * labelProjection r b = _
    split
    next h =>
      subst b
      simp [labelProjection,diagonal_mul_diagonal]
    next h =>
      change _ = (0 : Matrix I I ℂ)
      ext i j
      simp only [labelProjection,diagonal_mul_diagonal,diagonal_apply,Matrix.zero_apply]
      split_ifs <;> simp_all
  adj := by
    intro a
    change star (labelProjection r a) = labelProjection r a
    ext i j
    by_cases h : i = j
    · subst j; simp [labelProjection]
    · simp [labelProjection,h,Ne.symm h]

variable (s : I → I)

def sampleDiagonal := labelChannel (diagonalPartition s)

theorem sample_apply (X : Matrix I I ℂ) :
    sampleDiagonal s X = diagonal (fun i => X (s i) (s i)) := by
  rw [sampleDiagonal,label_apply]
  change ∑ t, X t t • labelProjection s t = _
  ext i j
  by_cases h : i = j
  · subst j; simp [Matrix.sum_apply,labelProjection]
  · simp [Matrix.sum_apply,labelProjection,h]

omit [Fintype K] [DecidableEq K] in
theorem sample_fixed (r : I → K) (hs : ∀ i, r (s i) = r i) (f : K → ℂ) :
    sampleDiagonal s (diagonal (f ∘ r)) = diagonal (f ∘ r) := by
  rw [sample_apply]
  simp [Function.comp_def,hs]

end
end Entropy
