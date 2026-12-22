import Entropy.Matrix.PairUnits
import Entropy.Matrix.FiniteClosure

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped Kronecker
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def operatorData (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    AlgebraData where
  carrier := H →L[ℂ] H

def representsFactor (N : VonNeumannAlgebra H) (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) :=
  ∀ a, a ∈ N ↔ ∃ x, f x = a

theorem factor_from_units {N : VonNeumannAlgebra H}
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (h : ∀ i k, f (single i k 1) ∈ N) (X : Matrix I I ℂ) : f X ∈ N := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [map_zero]; exact N.zero_mem
  | h_add x y hx hy => rw [map_add]; exact N.add_mem hx hy
  | h_std_basis i k t =>
    have ht : single i k t = t • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [ht,map_smul]
    exact N.toStarSubalgebra.smul_mem (h i k) t

theorem commuting_join [Nonempty I] [Nonempty K]
    {N L : VonNeumannAlgebra H} (hc : N ≤ L.commutant)
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (g : Matrix K K ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hf : representsFactor N f) (hg : representsFactor L g) :
    ∃ j : Matrix (I × K) (I × K) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H),
      representsFactor (N ⊔ L) j ∧ ∀ X Y, j (X ⊗ₖ Y) = f X * g Y := by
  have h₁ (X) : f X ∈ N := (hf _).mpr ⟨X,rfl⟩
  have h₂ (Y) : g Y ∈ L := (hg _).mpr ⟨Y,rfl⟩
  have hcomm (X Y) : Commute (f X) (g Y) :=
    (mem_commutant_iff.mp (hc (h₁ X)) _ (h₂ Y)).symm
  have hj' : ∃ j : Matrix (I × K) (I × K) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H),
      ∀ i k, j (single i k 1) = f (single i.1 k.1 1) * g (single i.2 k.2 1) :=
    commuting_matrix_product (T := operatorData H) f g hcomm
  obtain ⟨j,hj⟩ := hj'
  have he (X : Matrix I I ℂ) (Y : Matrix K K ℂ) : j (X ⊗ₖ Y) = f X * g Y := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => rw [add_kronecker,map_add,map_add,hx,hy,add_mul]
    | h_std_basis i k t =>
      have ht : single i k t = t • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [ht,smul_kronecker,map_smul,map_smul,smul_mul_assoc]
      congr 1
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add x y hx hy => rw [kronecker_add,map_add,map_add,hx,hy,mul_add]
      | h_std_basis u v z =>
        have hz : single u v z = z • single u v (1 : ℂ) := by
          rw [Matrix.smul_single,smul_eq_mul,mul_one]
        rw [hz,kronecker_smul,map_smul,map_smul,mul_smul_comm,single_kronecker_single,one_mul,hj]
  refine ⟨j,?_,he⟩
  let V := normalClosure (M := fullMatrix (I × K)) j
  have hle : N ⊔ L ≤ V := by
    apply sup_le
    · intro a ha
      obtain ⟨x,rfl⟩ := (hf a).mp ha
      apply (finite_representation_closed (M := fullMatrix (I × K)) j _).mpr
      exact ⟨x ⊗ₖ 1,by rw [he,map_one,mul_one]⟩
    · intro a ha
      obtain ⟨y,rfl⟩ := (hg a).mp ha
      apply (finite_representation_closed (M := fullMatrix (I × K)) j _).mpr
      exact ⟨1 ⊗ₖ y,by rw [he,map_one,one_mul]⟩
  intro a
  constructor
  · exact fun ha => (finite_representation_closed (M := fullMatrix (I × K)) j a).mp (hle ha)
  · rintro ⟨X,rfl⟩
    apply factor_from_units j _ X
    intro i k
    rw [hj]
    exact (N ⊔ L).mul_mem ((show N ≤ N ⊔ L from le_sup_left) (h₁ _))
      ((show L ≤ N ⊔ L from le_sup_right) (h₂ _))

end
end Entropy
