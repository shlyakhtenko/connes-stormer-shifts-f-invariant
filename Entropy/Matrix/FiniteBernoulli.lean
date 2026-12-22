import Entropy.Matrix.SummandColumns
import Entropy.Matrix.ColumnGram
import Entropy.Matrix.BernoulliCoordinates

namespace Entropy
open Matrix Finset
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 750000

theorem upgrade_matrix_coordinates {A : AlgebraData}
    (φ : A →ₚ[ℂ] ℂ) (hf : ∀ x, 0 < x → 0 < φ x)
    {κ : Type} [Fintype κ] [DecidableEq κ] (d : κ → Type)
    [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
    (e : A ≃ₐ[ℂ] ∀ a, Matrix (d a) (d a) ℂ) :
    Nonempty (A ≃⋆ₐ[ℂ] (sumAlgebra d).carrier) := by
  have step (a : κ) :
      ∃ u : Matrix (d a) (d a) ℂ ≃ₐ[ℂ] Matrix (d a) (d a) ℂ,
        ∀ x, u (e (star x) a) = star (u (e x a)) := by
    obtain ⟨v,hv,hm⟩ := summand_columns (A := A) e a
    let f : A →ₐ[ℂ] Matrix (d a) (d a) ℂ := {
      toFun := fun x => e x a
      map_one' := by simp
      map_zero' := by simp
      map_mul' := by intros; simp
      map_add' := by intros; simp
      commutes' := by intro c; rw [e.commutes]; rfl }
    exact gram_change_basis (A := A) f _ (column_gram_pos (A := A) φ v hf hv)
      (column_gram_adjoint (A := A) φ v f hm)
  choose u hu using step
  let w := e.trans (AlgEquiv.piCongrRight u)
  exact ⟨StarAlgEquiv.ofAlgEquiv w (fun x => funext fun a => hu a x)⟩

theorem finite_cstar_coordinates (B : Block) (φ : B →ₚ[ℂ] ℂ)
    (hf : ∀ x, 0 < x → 0 < φ x) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (B.carrier ≃⋆ₐ[ℂ] (sumAlgebra (fun i => Fin (d i))).carrier) := by
  obtain ⟨n,d,hd,⟨e⟩⟩ := finite_cstar_algebra_coordinates B
  letI (i : Fin n) : NeZero (d i) := hd i
  letI (i : Fin n) : Nonempty (Fin (d i)) := inferInstance
  exact ⟨n,d,hd,upgrade_matrix_coordinates (A := B.toAlgebraData) φ hf (fun i => Fin (d i)) e⟩

theorem finite_bernoulli_shift (B : Block) (φ : B →ₚ[ℂ] ℂ)
    (h1 : φ 1 = 1) (hf : ∀ x, 0 < x → 0 < φ x)
    (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ (n : ℕ) (k : Fin n → ℕ)
      (e : (sumAlgebra (fun i => Fin (k i))).carrier ≃⋆ₐ[ℂ] B.carrier)
      (p : Fin n → ℝ) (D : ∀ i, Density (Fin (k i))),
      (∀ i, NeZero (k i)) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, (D i).matrix.PosDef) ∧
      (∀ X, φ (e X) = sumState (fun i => Fin (k i)) p D X) ∧
      BernoulliValues (A := B.toAlgebraData) φ ι
        (spectralSum p + ∑ i, p i * vonEntropy (D i)) (spectralSum p) := by
  obtain ⟨n,k,hk,⟨e⟩⟩ := finite_cstar_coordinates B φ hf
  letI (i : Fin n) : NeZero (k i) := hk i
  letI (i : Fin n) : Nonempty (Fin (k i)) := inferInstance
  obtain ⟨p,D,hp,ht,hd,he,hv⟩ :=
    presented_bernoulli (A := B.toAlgebraData) φ (fun i => Fin (k i)) ι e.symm h1 hf
  exact ⟨n,k,e.symm,p,D,hk,hp,ht,hd,he,hv⟩

end
end Entropy
