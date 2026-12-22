import Entropy.Matrix.TestLimit
import Mathlib.Analysis.InnerProductSpace.GramMatrix

namespace Entropy
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker InnerProductSpace
noncomputable section
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Matrix coefficients for commuting left and opposite right actions. -/
structure VectorPairing (M : AlgebraData) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  form : M →ₗ[ℂ] M →ₗ[ℂ] ℂ
  vec : M → M → H
  unit : form 1 1 = 1
  gram_eq : ∀ a b c d, form (star a * b) (star d * c) = ⟪vec a c, vec b d⟫_ℂ

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (p : VectorPairing M H) (u : Channel (fullMatrix ι) M) (v : Channel (fullMatrix κ) M)

def pairingMatrix : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun i j => p.form (u (single j.1 i.1 1)) (v (single i.2 j.2 1))

theorem unit_gram [Nonempty ι] :
    ∃ b : ι → ι → M, ∀ i j, u (single i j 1) = ∑ k, star (b k i) * b k j := by
  obtain ⟨b,h⟩ := channel_gram u (fun i => single (Classical.arbitrary ι) i 1)
  refine ⟨b,fun i j => ?_⟩
  simpa only [star_eq_conjTranspose,conjTranspose_single,star_one,
    single_mul_single_same,one_mul] using h i j

theorem pairing_positive [Nonempty ι] [Nonempty κ] :
    (pairingMatrix p u v).PosSemidef := by
  obtain ⟨a,ha⟩ := unit_gram u
  obtain ⟨b,hb⟩ := unit_gram v
  let w (k : ι) (l : κ) (i : ι × κ) := p.vec (a k i.1) (b l i.2)
  have e : pairingMatrix p u v = (∑ k, ∑ l, gram ℂ (w k l))ᵀ := by
    ext i j
    simp only [pairingMatrix,of_apply,ha,hb,map_sum,LinearMap.sum_apply,
      transpose_apply,Matrix.sum_apply,gram_apply,w,p.gram_eq]
    exact Finset.sum_comm
  rw [e]
  apply PosSemidef.transpose
  exact (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    (posSemidef_gram ℂ (w k l)).nonneg).posSemidef

theorem pairing_normalized : (pairingMatrix p u v).trace = 1 := by
  have hu : ∑ i, u (single i i 1) = 1 := by
    rw [← map_sum,Matrix.sum_single_one,u.unital]
  have hv : ∑ j, v (single j j 1) = 1 := by
    rw [← map_sum,Matrix.sum_single_one,v.unital]
  have e : p.form (∑ i, u (single i i 1)) (∑ j, v (single j j 1)) = 1 := by
    rw [hu,hv,p.unit]
  simp only [map_sum,LinearMap.sum_apply] at e
  rw [Finset.sum_comm] at e
  simpa only [trace,Fintype.sum_prod_type,diag_apply,pairingMatrix,of_apply] using e

def jointDensity [Nonempty ι] [Nonempty κ] : Density (ι × κ) :=
  ⟨pairingMatrix p u v,pairing_positive p u v,pairing_normalized p u v⟩

variable [Nonempty ι] [Nonempty κ]

theorem pairing_trace (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    ((jointDensity p u v).matrix * (X ⊗ₖ Yᵀ)).trace = p.form (u X) (v Y) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B ha hb =>
    rw [add_kronecker,Matrix.mul_add,trace_add,ha,hb,map_add,map_add,LinearMap.add_apply]
  | h_std_basis i j z =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B ha hb =>
      rw [transpose_add,kronecker_add,Matrix.mul_add,trace_add,ha,hb,map_add,map_add]
    | h_std_basis a b w =>
      have hu : u (single i j z) = z • u (single i j 1) := by
        simpa [Matrix.smul_single] using map_smul u.cp z (single i j 1)
      have hv : v (single a b w) = w • v (single a b 1) := by
        simpa [Matrix.smul_single] using map_smul v.cp w (single a b 1)
      rw [transpose_single,single_kronecker_single,trace_mul_single,hu,hv,map_smul,
        map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      change p.form (u (single i j 1)) (v (single a b 1)) * (z * w) = _
      ring

theorem pairing_left (X : Matrix ι ι ℂ) :
    ((marginalA (jointDensity p u v)).matrix * X).trace = p.form (u X) 1 := by
  have h := pairing_trace p u v X 1
  rw [transpose_one,trace_localA,v.unital] at h
  exact h

theorem pairing_right (Y : Matrix κ κ ℂ) :
    ((marginalB (jointDensity p u v)).matrix * Yᵀ).trace = p.form 1 (v Y) := by
  have h := pairing_trace p u v 1 Y
  rw [trace_localB,u.unital] at h
  exact h

theorem pairing_fixed_left {δ : Type} [Fintype δ] [DecidableEq δ] [Nonempty δ]
    (w : Channel (fullMatrix δ) M) :
    marginalA (jointDensity p u v) = marginalA (jointDensity p u w) := by
  apply density_ext
  ext i j
  have h := (pairing_left p u v (single j i 1)).trans (pairing_left p u w (single j i 1)).symm
  simpa [trace_mul_single] using h

/-- A unit vector and commuting unital left and right star actions. -/
structure PairActions (M : AlgebraData) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  ξ : H
  norm : ⟪ξ,ξ⟫_ℂ = 1
  left : M →ₗ[ℂ] H →ₗ[ℂ] H
  right : M →ₗ[ℂ] H →ₗ[ℂ] H
  left_one : ∀ x, left 1 x = x
  right_one : ∀ x, right 1 x = x
  left_mul : ∀ a b x, left (a * b) x = left a (left b x)
  right_mul : ∀ a b x, right (a * b) x = right b (right a x)
  left_star : ∀ a x y, ⟪x,left (star a) y⟫_ℂ = ⟪left a x,y⟫_ℂ
  right_star : ∀ a x y, ⟪x,right (star a) y⟫_ℂ = ⟪right a x,y⟫_ℂ
  commute : ∀ a b x, left a (right b x) = right b (left a x)

def actionPairing (s : PairActions M H) : VectorPairing M H where
  form :=
    { toFun := fun a =>
        { toFun := fun b => ⟪s.ξ,s.left a (s.right b s.ξ)⟫_ℂ
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  vec a c := s.left a (s.right (star c) s.ξ)
  unit := by
    change ⟪s.ξ,s.left 1 (s.right 1 s.ξ)⟫_ℂ = 1
    rw [s.left_one,s.right_one,s.norm]
  gram_eq := by
    intro a b c d
    change ⟪s.ξ,s.left (star a * b) (s.right (star d * c) s.ξ)⟫_ℂ = _
    rw [s.left_mul,s.right_mul,s.left_star,s.commute b c,
      s.commute a (star c),← s.right_star,star_star]

end
end Entropy
