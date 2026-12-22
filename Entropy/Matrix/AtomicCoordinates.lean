import Entropy.Matrix.StateMatrix
import Entropy.Matrix.Diagonal

namespace Entropy
open Matrix Finset Real
open scoped ComplexOrder
noncomputable section
variable {A : AlgebraData} {I J : Type} [Fintype I] [Fintype J]
  {φ : A →ₚ[ℂ] ℂ} {p : I → ℝ} {q : J → ℝ}

structure AtomicCoordinates (A : AlgebraData) (φ : A →ₚ[ℂ] ℂ) (p : I → ℝ) where
  proj : I → A
  eval : I → (A →ₗ[ℂ] ℂ)
  ne : ∀ i, proj i ≠ 0
  star_eq : ∀ i, star (proj i) = proj i
  idem : ∀ i, proj i * proj i = proj i
  total : ∑ i, proj i = 1
  unit : ∀ i, eval i 1 = 1
  pos : ∀ i x, 0 ≤ eval i (star x * x)
  corner : ∀ i x, proj i * x * proj i = eval i x • proj i
  prob : ∀ i, φ (proj i) = (p i : ℂ)
  state : ∀ x, φ x = ∑ i, (p i : ℂ) * eval i x

variable (u : AtomicCoordinates A φ p) (v : AtomicCoordinates A φ q)

theorem corner_reciprocity (i : I) (j : J) :
    u.eval i (v.proj j) = v.eval j (u.proj i) := by
  by_cases h : u.proj i * v.proj j = 0
  · have h₁ := u.corner i (v.proj j)
    rw [h,zero_mul,eq_comm,smul_eq_zero] at h₁
    have h₂ := v.corner j (u.proj i)
    rw [mul_assoc,h,mul_zero,eq_comm,smul_eq_zero] at h₂
    exact (h₁.resolve_right (u.ne i)).trans (h₂.resolve_right (v.ne j)).symm
  have ht : (u.eval i (v.proj j) - v.eval j (u.proj i)) • (u.proj i * v.proj j) = 0 := by
    rw [sub_smul,← smul_mul_assoc,← u.corner,← mul_smul_comm,← v.corner]
    simp only [mul_assoc,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_right h)

include u v in
theorem coordinate_entropy_le (hq : ∀ j, 0 ≤ q j) :
    spectralSum q ≤ spectralSum p := by
  let w := fun i j => (v.eval j (u.proj i)).re
  have hw (i j) : 0 ≤ w i j := by
    have h := v.pos j (u.proj i)
    rw [u.star_eq,u.idem] at h
    exact (Complex.nonneg_iff.mp h).1
  have hc (j) : ∑ i, w i j = 1 := by
    unfold w
    rw [← Complex.re_sum,← map_sum,u.total,v.unit,Complex.one_re]
  have hr (i) : ∑ j, w i j = 1 := by
    unfold w
    simp_rw [← corner_reciprocity u v i]
    rw [← Complex.re_sum,← map_sum,v.total,u.unit,Complex.one_re]
  have he (i) : p i = ∑ j, w i j * q j := by
    have h := congrArg Complex.re ((u.prob i).symm.trans (v.state (u.proj i)))
    simpa [w,Complex.re_sum,mul_comm] using h
  have h (i) : ∑ j, w i j * negMulLog (q j) ≤ negMulLog (p i) := by
    rw [he i]
    exact concaveOn_negMulLog.le_map_sum (fun j _ => hw i j) (hr i) (fun j _ => hq j)
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_comm] at hh
  simpa only [← sum_mul,hc,one_mul,spectralSum] using hh

def EntropySpectrum (A : AlgebraData) (φ : A →ₚ[ℂ] ℂ) : Set ℝ :=
  {r | ∃ (K : Type) (_ : Fintype K) (w : K → ℝ),
    (∀ i, 0 ≤ w i) ∧ Nonempty (AtomicCoordinates A φ w) ∧ spectralSum w = r}

def baseStateEntropy (A : AlgebraData) (φ : A →ₚ[ℂ] ℂ) : ℝ :=
  sInf (EntropySpectrum A φ)

include u in
theorem coordinates_entropy (hp : ∀ i, 0 ≤ p i) :
    baseStateEntropy A φ = spectralSum p := by
  have h : EntropySpectrum A φ = {spectralSum p} := by
    ext r
    constructor
    · rintro ⟨K,_,w,hw,⟨z⟩,rfl⟩
      exact le_antisymm (coordinate_entropy_le u z hw) (coordinate_entropy_le z u hp)
    · rintro rfl
      exact ⟨I,inferInstance,p,hp,⟨u⟩,rfl⟩
  rw [baseStateEntropy,h,csInf_singleton]

end
end Entropy
