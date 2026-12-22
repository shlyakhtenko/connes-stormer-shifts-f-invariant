import Entropy.Matrix.CenterSampling

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] (l : I → K)
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : Channel T T)
  (hP : ∀ A (i k : Config A I),
    P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      tensorWord (labelUnits l S b) i k)

include hP in
omit [Nontrivial T] in
theorem pinched_site (g : G) (X : Matrix I I ℂ) :
    P (S.site g (b X)) = S.site g (b (pinch l X)) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,hx,hy]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,map_smul,map_smul,map_smul]
    have h := hP {g} (fun _ => i) (fun _ => k)
    simp only [tensorWord,Finset.noncommProd_singleton,wordEntry,dif_pos (mem_singleton_self g)] at h
    exact congrArg (fun a : T => z • a) h

include hP in
theorem pinched_site_commutant (a : H →L[ℂ] H) :
    a ∈ pinchedCommutant π P ↔ ∀ g X, Commute (π (S.site g (b (pinch l X)))) a := by
  rw [pinched_commutant_iff]
  constructor
  · intro h g X
    rw [← pinched_site l S b P hP]
    exact h _
  intro h x
  have hc : Continuous π := by fun_prop
  have hd := channel_continuous P
  refine tensor_word_induction S b (fun y => Commute (π (P y)) a)
    (isClosed_eq (show Continuous (fun y => π (P y) * a) by fun_prop)
      (show Continuous (fun y => a * π (P y)) by fun_prop)) ?_ ?_ ?_ ?_ x
  · dsimp only
    rw [map_zero,map_zero]; exact Commute.zero_left _
  · intro u v hu hv
    rw [map_add,map_add]; exact hu.add_left hv
  · intro c u hu
    rw [map_smul,map_smul]; exact hu.smul_left c
  · intro A i k
    rw [hP,tensorWord,Finset.map_noncommProd]
    symm
    apply noncommProd_commute
    intro g hg
    rw [wordEntry,dif_pos hg]
    exact (h g (single (i ⟨g,hg⟩) (k ⟨g,hg⟩) 1)).symm

section
variable {α : Type} [Fintype α] [DecidableEq α]
  (d : α → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]

theorem extract_pinch (X : Matrix (Σ a, d a) (Σ a, d a) ℂ) :
    blockEmbed d (extractBlocks d X) = pinch Sigma.fst X := by
  change blockDiagonal' (extractBlocks d X) = _
  ext ⟨a,i⟩ ⟨c,j⟩
  rw [pinch_entry]
  by_cases h : a = c
  · subst c
    rw [blockDiagonal'_apply_eq,if_pos rfl]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ h,if_neg h]

theorem pinch_embed (X : sumAlgebra d) :
    pinch Sigma.fst (blockEmbed d X) = blockEmbed d X := by
  rw [← extract_pinch]
  have he : extractBlocks d (blockEmbed d X) = X := by
    funext a
    ext i j
    exact Matrix.blockDiagonal'_apply_eq X a i j
  rw [he]

variable [Nonempty (Σ a, d a)]
  (e : Matrix (Σ a, d a) (Σ a, d a) ℂ ≃⋆ₐ[ℂ] S.base)

theorem sum_site_commutant
    (hp : ∀ A (i k : Config A (Σ a, d a)),
      P (tensorWord (localUnits S.site S.commute (baseHom S e)) i k) =
        tensorWord (labelUnits Sigma.fst S e) i k)
    (a : H →L[ℂ] H) :
    a ∈ pinchedCommutant π P ↔
      ∀ g (X : sumAlgebra d), Commute (π (S.site g (e (blockEmbed d X)))) a := by
  rw [pinched_site_commutant Sigma.fst S e π P hp]
  constructor
  · intro h g X
    exact (congrArg (fun Y => Commute (π (S.site g (e Y))) a)
      (pinch_embed d X)).mp (h g (blockEmbed d X))
  · intro h g X
    rw [← extract_pinch]
    exact h g _

end
end
end Entropy
