import Entropy.Matrix.VariationalSites

namespace Entropy
open VonNeumannAlgebra FreeGroup
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) (hv : ‖v‖ = 1)

include hv in
theorem variational_tree {ι : Type} [DecidableEq ι] [Fintype ι]
    (W : FreeGroup ι → VonNeumannAlgebra H)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (P Q : VonNeumannAlgebra H)
    (hP : P = (Q ⊔ sitesJoin W Set.univ).commutant)
    (hQ : Q = (P ⊔ sitesJoin W Set.univ).commutant)
    (hp : partitionLimit P)
    (hi : ∀ g A, siteConditional v W (leftSet g A) P = siteConditional v W A P)
    (hj : ∀ g A, siteConditional v W (leftSet g A) Q = siteConditional v W A Q) :
    (∀ r, 0 ≤ F shift (fun A => siteConditional v W A P + siteConditional v W A Q)
      (ball ι r)) ∧
      f (fun A => siteConditional v W A P) ≠ ⊥ ∧ f (fun A => siteConditional v W A Q) ≠ ⊥ ∧
      0 ≤ f (fun A => siteConditional v W A P) + f (fun A => siteConditional v W A Q) :=
  scoped_conditioned_tree W _ (variational_site_laws v hv W hw hc) P Q hP hQ
    (Or.inl hp) (Or.inr ⟨P,hp,complementary_commutes W P Q hP,hQ⟩) hi hj

include hv in
theorem symmetric_tree {ι : Type} [DecidableEq ι] [Fintype ι]
    (W : FreeGroup ι → VonNeumannAlgebra H)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (P : VonNeumannAlgebra H) (hP : P = (P ⊔ sitesJoin W Set.univ).commutant)
    (hp : partitionLimit P)
    (hi : ∀ g A, siteConditional v W (leftSet g A) P = siteConditional v W A P) :
    0 ≤ f (fun A => siteConditional v W A P) := by
  have h := (variational_tree v hv W hw hc P P hP hP hp hi hi).2.2.2
  by_contra! he
  exact (lt_of_le_of_lt (add_le_add_left he.le _) (by simpa using he)).not_ge h

end
end Entropy
