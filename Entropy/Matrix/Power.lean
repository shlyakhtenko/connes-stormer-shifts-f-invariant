import Entropy.Matrix.TensorWord
import Entropy.Matrix.SSA

namespace Entropy
open Finset Matrix
open scoped ComplexOrder
noncomputable section
variable {G I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]

def powerEntry (ρ : Density I) {A : Finset G} (x y : Config A I) : ℂ :=
  ∏ g ∈ A, if h : g ∈ A then ρ.matrix (x ⟨g,h⟩) (y ⟨g,h⟩) else 1

theorem power_exists (ρ : Density I) (A : Finset G) :
    ∃ P : Density (Config A I), (∀ x y, P.matrix x y = powerEntry ρ x y) ∧
      vonEntropy P = size A * vonEntropy ρ := by
  induction A using Finset.induction_on with
  | empty =>
    letI : Unique (Config (∅ : Finset G) I) :=
      { default := fun i => False.elim (notMem_empty _ i.property)
        uniq := fun x => funext fun i => False.elim (notMem_empty _ i.property) }
    let P : Density (Config (∅ : Finset G) I) :=
      ⟨1, Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
    refine ⟨P, fun x y => ?_, ?_⟩
    · rw [Subsingleton.elim x y]
      simp [P, powerEntry]
    · have h := vonEntropy_bounds P
      simp [size] at h ⊢
      exact le_antisymm h.2 h.1
  | @insert g A hg ih =>
    obtain ⟨P, hp, he⟩ := ih
    refine ⟨relabel (insertConfig hg).symm (productDensity ρ P), fun x y => ?_, ?_⟩
    · change ρ.matrix (x ⟨g,by simp⟩) (y ⟨g,by simp⟩) *
        P.matrix (fun i => x ⟨i.val,mem_insert_of_mem i.property⟩)
          (fun i => y ⟨i.val,mem_insert_of_mem i.property⟩) = _
      rw [hp]
      unfold powerEntry
      rw [prod_insert hg, dif_pos (mem_insert_self g A)]
      congr 1
      apply prod_congr rfl
      intro i hi
      rw [dif_pos hi, dif_pos (mem_insert_of_mem hi)]
    · rw [relabel_entropy, entropy_product, he]
      simp [size, card_insert_of_notMem hg]
      ring

theorem power_entropy (ρ : Density I) {A : Finset G} (P : Density (Config A I))
    (hp : ∀ x y, P.matrix x y = powerEntry ρ x y) :
    vonEntropy P = size A * vonEntropy ρ := by
  obtain ⟨Q, hq, he⟩ := power_exists ρ A
  have h : P = Q := density_ext (Matrix.ext fun x y => (hp x y).trans (hq x y).symm)
  exact h.symm ▸ he

omit [DecidableEq I] in
theorem power_entry_prod (ρ : Density I) {A : Finset G} (x y : Config A I) :
    powerEntry ρ x y = ∏ i : A, ρ.matrix (x i) (y i) := by
  unfold powerEntry
  rw [← prod_attach]
  simp

def splitConfig (A : Finset G) (I : Type) :
    Config A (I × I) ≃ Config A I × Config A I where
  toFun x := (fun g => (x g).1, fun g => (x g).2)
  invFun x g := (x.1 g, x.2 g)
  left_inv _ := rfl
  right_inv _ := rfl

theorem joint_power_entropies (ρ : Density (I × I)) {A : Finset G}
    (P : Density (Config A I × Config A I))
    (hp : ∀ x y, P.matrix x y =
      ∏ i : A, ρ.matrix (x.1 i,x.2 i) (y.1 i,y.2 i)) :
    vonEntropy P = size A * vonEntropy ρ ∧
    vonEntropy (marginalA P) = size A * vonEntropy (marginalA ρ) ∧
    vonEntropy (marginalB P) = size A * vonEntropy (marginalB ρ) := by
  refine ⟨?_, power_entropy _ _ ?_, power_entropy _ _ ?_⟩
  · rw [← relabel_entropy (splitConfig A I) P]
    apply power_entropy
    intro x y
    rw [power_entry_prod]
    exact hp _ _
  · intro x y
    simp only [marginalA_entry, hp, power_entry_prod]
    exact (Fintype.prod_sum (fun i : A => fun j : I => ρ.matrix (x i,j) (y i,j))).symm
  · intro x y
    simp only [marginalB_entry, hp, power_entry_prod]
    exact (Fintype.prod_sum (fun i : A => fun j : I => ρ.matrix (j,x i) (j,y i))).symm

end
end Entropy
