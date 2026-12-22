import Entropy.Matrix.Pairing

namespace Entropy
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
noncomputable section
variable {T : AlgebraData} {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
local instance gramMatrixCStar (δ : Type) [Fintype δ] [DecidableEq δ] :
    CStarAlgebra (Matrix δ δ ℂ) := (fullMatrix δ).algebra

def fromUnits (b : ι → ι → T) : Matrix ι ι ℂ →ₗ[ℂ] T where
  toFun X := ∑ i, ∑ j, X i j • b i j
  map_add' X Y := by simp [add_smul,sum_add_distrib]
  map_smul' z X := by simp [Finset.smul_sum,mul_smul]

theorem fromUnits_single (b : ι → ι → T) (i j : ι) :
    fromUnits b (single i j 1) = b i j := by
  simp [fromUnits,single_apply,ite_and,ite_smul]

omit [DecidableEq ι] in
theorem fromUnits_gram (b : ι → ι → T) (a : τ → ι → T)
    (h : ∀ i j, b i j = ∑ t, star (a t i) * a t j)
    (X Y : Matrix ι ι ℂ) :
    fromUnits b (Xᴴ * Y) =
      ∑ t, ∑ r, star (∑ i, X r i • a t i) * (∑ j, Y r j • a t j) := by
  change (∑ i, ∑ j, (Xᴴ * Y) i j • b i j) = _
  simp only [Matrix.mul_apply,conjTranspose_apply,h,Finset.sum_smul,Finset.smul_sum]
  simp only [star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,Finset.smul_sum,smul_smul,Complex.star_def]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext r
    arg 2
    ext i
    rw [sum_comm]
  conv_lhs =>
    arg 2
    ext r
    rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  simp only [mul_comm]

theorem fromUnits_positive (b : ι → ι → T) (a : τ → ι → T)
    (h : ∀ i j, b i j = ∑ t, star (a t i) * a t j)
    (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) (fullMatrix ι).carrier) (hx : 0 ≤ X) :
    0 ≤ X.map (fromUnits b) := by
  obtain ⟨Y,rfl⟩ := star_factor hx
  let N (t : τ) (r : ι) : CStarMatrix (Fin n) (Fin n) T :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => ∑ k, Y i j r k • a t k)
  suffices e : (star Y * Y).map (fromUnits b) = ∑ t, ∑ r, star (N t r) * N t r by
    rw [e]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => star_mul_self_nonneg _
  apply CStarMatrix.ext
  intro i j
  let ev : CStarMatrix (Fin n) (Fin n) T →+ T :=
    { toFun := fun Z => Z i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change fromUnits b ((star Y * Y) i j) = ev (∑ t, ∑ r, star (N t r) * N t r)
  have hev (Z : CStarMatrix (Fin n) (Fin n) T) : ev Z = Z i j := rfl
  rw [CStarMatrix.mul_apply]
  simp only [_root_.map_sum]
  simp only [hev,CStarMatrix.mul_apply,CStarMatrix.star_apply,
    star_eq_conjTranspose,fromUnits_gram b a h]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  rfl

def gramChannel (b : ι → ι → T) (a : τ → ι → T)
    (h : ∀ i j, b i j = ∑ t, star (a t i) * a t j)
    (hu : ∑ i, b i i = 1) : Channel (fullMatrix ι) T where
  cp := { toLinearMap := fromUnits b, map_cstarMatrix_nonneg' := fromUnits_positive b a h }
  unital := by
    change fromUnits b 1 = 1
    rw [← Matrix.sum_single_one,map_sum]
    simp only [fromUnits_single,hu]

end
end Entropy
