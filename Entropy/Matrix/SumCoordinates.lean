import Entropy.Matrix.ProjectedCoordinates

namespace Entropy
open Finset Matrix
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] (d : α → Type)
  [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]

def sumPairs : (Σ a, d a × d a) ≃ PairsOf (Sigma.fst : (Σ a, d a) → α) :=
  Equiv.ofBijective (fun p => ⟨(⟨p.1,p.2.1⟩,⟨p.1,p.2.2⟩),rfl⟩) (by
    constructor
    · rintro ⟨a,i,j⟩ ⟨b,k,l⟩ h
      have e : a = b := congrArg (fun z => z.val.1.1) h
      subst b
      simp at h
      simp [h]
    · rintro ⟨⟨⟨a,i⟩,⟨b,j⟩⟩,h⟩
      change a = b at h
      subst b
      exact ⟨⟨a,i,j⟩,rfl⟩)

omit [∀ a, Nonempty (d a)] in
theorem sum_count :
    Fintype.card (PairsOf (Sigma.fst : (Σ a, d a) → α)) = Module.finrank ℂ (sumAlgebra d) := by
  rw [← Fintype.card_congr (sumPairs d),Fintype.card_sigma]
  change _ = Module.finrank ℂ (∀ a, Matrix (d a) (d a) ℂ)
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix]

theorem sum_pinch (X : Matrix (Σ a, d a) (Σ a, d a) ℂ) :
    blockEmbed d ((sumRetract d).project X) = pinch Sigma.fst X := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change blockDiagonal' (extractBlocks d X) ⟨a,i⟩ ⟨b,j⟩ = if a = b then _ else 0
  by_cases h : a = b
  · subst b
    rw [blockDiagonal'_apply_eq,if_pos rfl]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ h,if_neg h]

theorem sum_blocks : HasBlocks Sigma.fst (sumRetract d).project := by
  have hi : Function.Injective (blockEmbed d) := by
    intro x y h
    exact Function.LeftInverse.injective
      (show Function.LeftInverse (sumRetract d).project (blockEmbed d) from
        (sumRetract d).retract) h
  constructor
  · intro i j h
    apply hi
    rw [sum_pinch,pinch_single,if_neg h,map_zero]
  intro i j k l
  apply hi
  rw [map_mul,sum_pinch,sum_pinch,pinch_single,pinch_single]
  by_cases hij : i.1 = j.1
  · by_cases hj : j = k
    · subst k
      rw [if_pos hij,if_pos (show j = j ∧ i.1 = j.1 from ⟨rfl,hij⟩),sum_pinch,pinch_single]
      by_cases hjl : j.1 = l.1 <;> simp [hij,hjl]
    · by_cases hkl : k.1 = l.1 <;>
        simp [hij,hj,hkl,single_mul_single_of_ne (1 : ℂ) i j k hj]
  · simp [hij]

variable {B : AlgebraData} (b : (sumAlgebra d).carrier ≃⋆ₐ[ℂ] B)

def sumProjection : Channel (fullMatrix (Σ a, d a)) B :=
  (homChannel (A := sumAlgebra d) (B := B) b).comp (sumRetract d).project

theorem sum_projection_blocks : HasBlocks Sigma.fst (sumProjection d b) := by
  constructor
  · intro i j h
    change b ((sumRetract d).project (single i j 1)) = 0
    rw [(sum_blocks d).1 i j h,map_zero]
  intro i j k l
  change b ((sumRetract d).project (single i j 1)) * b ((sumRetract d).project (single k l 1)) =
    if j = k ∧ i.1 = j.1 then b ((sumRetract d).project (single i l 1)) else 0
  rw [← map_mul,(sum_blocks d).2]
  split <;> simp

theorem sum_projection_onto : Function.Surjective (sumProjection d b) := by
  intro y
  refine ⟨(sumRetract d).embed (b.symm y),?_⟩
  change b ((sumRetract d).project ((sumRetract d).embed (b.symm y))) = y
  rw [(sumRetract d).retract,b.apply_symm_apply]

variable {G : Type} [Group G] [DecidableEq G] {T M : AlgebraData}
  (S : TensorSystem G T) (j : (sumAlgebra d).carrier ≃⋆ₐ[ℂ] S.base)
  [Nonempty α]

local instance nonemptySumIndex : Nonempty (Σ a, d a) :=
  ⟨⟨Classical.arbitrary α,Classical.arbitrary _⟩⟩

include j in
theorem sum_chart (φ : Channel T M) (σ : G →* (M ≃⋆ₐ[ℂ] M))
    (he : ∀ g x, φ (S.shift g x) = σ g (φ x)) :
    ∃ (q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A (Σ a, d a)))
      (w : ChannelFamily M (fun A : Finset G => Config A (Σ a, d a))),
      (∀ A, w.ch A = projectedRestriction S q φ A) ∧
      ∀ g, Translates w (Equiv.mulLeft g) (σ g) :=
  projected_chart S (sumProjection d j) Sigma.fst (sum_projection_blocks d j)
    (sum_projection_onto d j) ((sum_count d).trans j.toAlgEquiv.toLinearEquiv.finrank_eq) φ σ he

end
end Entropy
