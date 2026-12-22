import Entropy.Matrix.ComplementaryChain
import Entropy.Matrix.PartitionLimit
import Entropy.Matrix.ComplementaryJoins
import Entropy.Matrix.SiteLimit

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) (hv : ‖v‖ = 1) (W : G → VonNeumannAlgebra H)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)

include hv in
theorem factor_empty (N : VonNeumannAlgebra H) : factorEntropy v ⊥ N = 0 := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := scalar_matrix_factor (H := H)
  have h (L : VonNeumannAlgebra H) : independentSites v ⊥ L := by
    intro x hx y hy
    have he := mem_commutant_iff.mp ((show (⊥ : VonNeumannAlgebra H) ≤ L.commutant from bot_le) hx) y hy
    rw [← he,independent_scalar v hv L _ hy _ hx,mul_comm]
  have h₁ := (conditional_upper_iff f hf v hv (show (⊥ : VonNeumannAlgebra H) ≤ N.commutant
    from bot_le)).2.mpr (h N)
  have h₂ := (conditional_lower_iff f hf v hv (show (⊥ : VonNeumannAlgebra H) ≤ N.commutant
    from bot_le)).2.mpr (h _)
  rw [factor_entropy_eq f hf v hv bot_le]
  linarith

def siteScope (N : VonNeumannAlgebra H) : Prop := partitionLimit N ∨
  ∃ P : VonNeumannAlgebra H, partitionLimit P ∧ P ≤ (sitesJoin W Set.univ).commutant ∧
    N = (P ⊔ sitesJoin W Set.univ).commutant

def siteConditional (A : Finset G) (N : VonNeumannAlgebra H) :=
  factorEntropy v (sitesJoin W A) N

omit [Nontrivial H] in
include hw hc in
theorem sites_complement_limit (P : VonNeumannAlgebra H) (hp : partitionLimit P)
    (h : P ≤ (sitesJoin W Set.univ).commutant) (F : Finset G) :
    partitionLimit (sitesJoin W F ⊔ (P ⊔ sitesJoin W Set.univ).commutant).commutant := by
  let U := (↑F : Set G)ᶜ
  let B := P ⊔ sitesJoin W U
  have hb := condition_sites W P h U
  have hm : partitionLimit B := partition_limit_sites W hw hc P hp U hb
  have hu : sitesJoin W F ≤ B.commutant :=
    vn_commute_flip (sup_le (condition_sites W P h F)
      (sitesJoin_commute W hc disjoint_compl_left))
  obtain ⟨I,fi,di,ni,f,hf⟩ := finite_sites_factor W hw hc F
  have he : P ⊔ sitesJoin W Set.univ = sitesJoin W F ⊔ B := by
    unfold B
    rw [sup_left_comm,← sitesJoin_union]
    simp [U]
  rw [he,← relative_commutant_join f hf hu,commutant_commutant]
  exact hm

end
end Entropy
