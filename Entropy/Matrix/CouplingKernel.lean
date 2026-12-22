import Entropy.Matrix.Pairing
import Mathlib.Analysis.InnerProductSpace.Completion

namespace Entropy
open Matrix Finset
open scoped ComplexOrder MatrixOrder InnerProductSpace
noncomputable section
variable {X : Type}

structure PositiveKernel (X : Type) where
  coeff : X → X → ℂ
  pos : ∀ {I : Type} [Fintype I] [Nonempty I] (a : I → X),
    (Matrix.of fun i j => coeff (a i) (a j)).PosSemidef

variable {M A B : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (u : Channel A M) (v : Channel B M)

def couplingKernel : PositiveKernel (A × B) where
  coeff x y := p.form (u (star x.1 * y.1)) (v (y.2 * star x.2))
  pos := by
    intro I _ _
    classical
    intro a
    obtain ⟨r,hr⟩ := channel_gram u (fun i => (a i).1)
    obtain ⟨s,hs⟩ := channel_gram v (fun i => star (a i).2)
    simp only [star_star] at hs
    let w (k l i : I) := p.vec (r k i) (s l i)
    have he : (Matrix.of fun i j => p.form (u (star (a i).1 * (a j).1))
        (v ((a j).2 * star (a i).2))) = ∑ k, ∑ l, gram ℂ (w k l) := by
      ext i j
      simp only [of_apply,hr,hs,map_sum,LinearMap.sum_apply,Matrix.sum_apply,gram_apply,w,p.gram_eq]
      exact Finset.sum_comm
    rw [he]
    exact (sum_nonneg fun k _ => sum_nonneg fun l _ =>
      (posSemidef_gram ℂ (w k l)).nonneg).posSemidef

variable (K : PositiveKernel X)

theorem kernel_star (x y : X) : star (K.coeff y x) = K.coeff x y :=
  (K.pos (fun i : Bool => if i then x else y)).isHermitian.apply true false

theorem kernel_nonnegative (a : X →₀ ℂ) :
    0 ≤ (a.sum fun i z => a.sum fun j w => star z * w * K.coeff i j).re := by
  classical
  by_cases h : a.support.Nonempty
  · letI := h.to_subtype
    have hp := (K.pos (fun i : a.support => i.val)).dotProduct_mulVec_nonneg
      (fun i => a i.val)
    have he : (a.sum fun i z => a.sum fun j w => star z * w * K.coeff i j) =
        ∑ i : a.support, ∑ j : a.support, star (a i.val) * a j.val * K.coeff i.val j.val := by
      simp only [Finsupp.sum,← Finset.sum_attach a.support]
      rfl
    rw [he]
    refine (Complex.nonneg_iff.mp ?_).1
    simpa only [dotProduct,mulVec,Pi.star_apply,of_apply,mul_sum,mul_assoc,mul_comm,mul_left_comm] using hp
  · simp [Finsupp.sum,not_nonempty_iff_eq_empty.mp h]

end
end Entropy
