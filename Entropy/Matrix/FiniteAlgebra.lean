import Entropy.Channel.Generating
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Entropy
open Matrix
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem cstar_square_zero {x : A} (hx : star x * x = 0) : x = 0 := by
  have h := CStarRing.norm_star_mul_self (x := x)
  rw [hx,norm_zero] at h
  exact norm_eq_zero.mp (mul_self_eq_zero.mp h.symm)

theorem cstar_nil_ideal (J : Ideal A) (h : IsNilpotent J) : J = ⊥ := by
  have step (n : ℕ) (hn : J ^ (2 ^ n) = ⊥) : J = ⊥ := by
    induction n with
    | zero => simpa only [pow_zero,Submodule.pow_one] using hn
    | succ n ih =>
      apply ih
      apply bot_unique
      intro x hx
      have hy := (J ^ (2 ^ n)).mul_mem_left (star x) hx
      have hz := Ideal.mul_mem_mul hy hy
      rw [pow_succ,mul_two,Submodule.pow_add _ (by positivity : 2 ^ n ≠ (0 : ℕ))] at hn
      rw [hn,Ideal.mem_bot] at hz
      apply Ideal.mem_bot.mpr
      apply cstar_square_zero
      apply cstar_square_zero
      simpa only [star_mul,star_star] using hz
  obtain ⟨n,hn⟩ := h
  apply step n
  exact bot_unique ((Ideal.pow_le_pow_right Nat.lt_two_pow_self.le).trans (le_of_eq hn))

theorem finite_cstar_semisimple (B : Block) : IsSemisimpleRing B.carrier := by
  letI : IsArtinianRing B.carrier := IsArtinianRing.of_finite ℂ B.carrier
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    (cstar_nil_ideal _ IsSemiprimaryRing.isNilpotent)

theorem finite_cstar_algebra_coordinates (B : Block) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (B.carrier ≃ₐ[ℂ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  letI := finite_cstar_semisimple B
  obtain ⟨n,D,d,hD,hA,hF,hd,⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℂ B.carrier
  let f (i : Fin n) : ℂ ≃ₐ[ℂ] D i :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (D i)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨n,d,hd,⟨e.trans (AlgEquiv.piCongrRight fun i => (f i).symm.mapMatrix)⟩⟩

end
end Entropy
