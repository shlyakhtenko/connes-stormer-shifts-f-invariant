import Entropy.Matrix.Retract
import Entropy.Matrix.Symmetry
import Entropy.Matrix.SiteDensity
import Entropy.Tree.Nielsen
import Entropy.Tree.ConditionalLimit

namespace Entropy
open FreeGroup Finset
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

theorem f_ne_top (a : D → ℝ) : Entropy.f (ι := ι) a ≠ ⊤ := by
  have h : f a ≤ (F shift a (ball ι 0) : EReal) :=
    iInf_le (fun A : {A : D // Rooted A} => (F shift a A.val : EReal))
      ⟨_,ball_rooted _⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h

theorem channel_basis_difference {L : Finset (G ⊕ G) → ℝ} {c d : D → ℝ}
    (hl : Submodular L) (hi : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U)
    (hc : Conditional (fun B A => pairEval L A B) c) (hd : Conditional (pairEval L) d)
    (ha : f (fun A => pairEval L A ∅) ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal))
    (hb : f (fun B => pairEval L ∅ B) ≠ (⊥ : EReal) ∨ f d ≠ (⊥ : EReal))
    (b₁ b₂ : FBasis ι) :
    basisInf (basisShift b₁) 1 (fun A => pairEval L A ∅) - basisInf (basisShift b₁) 1 c =
    basisInf (basisShift b₂) 1 (fun B => pairEval L ∅ B) - basisInf (basisShift b₂) 1 d := by
  have h := pair_law hl hi
  obtain ⟨⟨_,sc,ic⟩,⟨_,sd,id'⟩,_,_,h₁,h₂⟩ := exchange_exhaustions hl hi hc hd
  rw [f_basis_independent b₁ h.first.1 h.first.2,f_basis_independent b₁ sc ic,
    f_basis_independent b₂ h.swap.first.1 h.swap.first.2,f_basis_independent b₂ sd id']
  exact difference_eq (f_ne_top _) (f_ne_top _) (f_ne_top _) (f_ne_top _) ha hb
    (h₁.symm.trans h₂)

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  {T T' : AlgebraData} (S : TensorSystem (FreeGroup ι) T) (S' : TensorSystem (FreeGroup ι) T')
  {δ δ' : Finset (FreeGroup ι) → Type} [∀ U, Fintype (δ U)] [∀ U, DecidableEq (δ U)] [∀ U, Nonempty (δ U)]
  [∀ U, Fintype (δ' U)] [∀ U, DecidableEq (δ' U)] [∀ U, Nonempty (δ' U)]
  (r : ∀ U, MatrixRetract (S.block U).toAlgebraData (δ U))
  (r' : ∀ U, MatrixRetract (S'.block U).toAlgebraData (δ' U))
  (φ : Channel T M) (ψ : Channel T' M)

open Filter Topology

omit [DecidableEq ι] [Fintype ι] in
theorem one_sided_limit
    (symm : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x)
    (hg : Generating e S α φ)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (u : Channel (fullMatrix κ) M)
    (a b : D → ℝ)
    (ha : ∀ A, a A = vonEntropy (jointDensity p u (projectedRestriction S r φ A)))
    (hb : ∀ A, b A = matrixSiteEntropy p (projectedRestriction S r φ A)) :
    Tendsto (fun A => a A - b A) atTop (𝓝 (sInf (matrixTestValues p u))) := by
  exact Filter.Tendsto.congr' (Eventually.of_forall (fun U =>
    (joint_conditional_difference p symm u (projectedRestriction S r φ U)).trans
      (congrArg₂ (· - ·) (ha U).symm (hb U).symm)))
    (generating_projected_limit S r φ e α hg p u hn)

set_option maxHeartbeats 1200000 in
theorem paired_channel_independence
    (symm : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x)
    (hg : Generating e S α φ) (hg' : Generating e S' α ψ)
    {L : Finset (G ⊕ G) → ℝ}
    (hl : Submodular L) (hi : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U)
    (hj : ∀ A B, pairEval L A B = vonEntropy (jointDensity p
      (projectedRestriction S r φ A) (projectedRestriction S' r' ψ B)))
    (h₁ : ∀ A, pairEval L A ∅ = matrixSiteEntropy p (projectedRestriction S r φ A))
    (h₂ : ∀ B, pairEval L ∅ B = matrixSiteEntropy p (projectedRestriction S' r' ψ B)) :
    let a : D → ℝ := fun A => matrixSiteEntropy p (projectedRestriction S r φ A);
    let b : D → ℝ := fun B => matrixSiteEntropy p (projectedRestriction S' r' ψ B);
    let c : D → ℝ := fun A => sInf (matrixTestValues p (projectedRestriction S r φ A));
    let d : D → ℝ := fun B => sInf (matrixTestValues p (projectedRestriction S' r' ψ B));
    (Entropy.f (ι := ι) a ≠ (⊥ : EReal) ∨ f c ≠ (⊥ : EReal)) → (Entropy.f (ι := ι) b ≠ (⊥ : EReal) ∨ f d ≠ (⊥ : EReal)) → ∀ b₁ b₂ : FBasis ι,
    basisInf (basisShift b₁) 1 a - basisInf (basisShift b₁) 1 c =
    basisInf (basisShift b₂) 1 b - basisInf (basisShift b₂) 1 d := by
  intro a b c d ha hb b₁ b₂
  have hc : Conditional (fun B A => pairEval L A B) c :=
    fun A => one_sided_limit p e α S' r' ψ symm hn hg' (projectedRestriction S r φ A)
      (pairEval L A) (pairEval L ∅) (hj A) h₂
  have hd : Conditional (pairEval L) d :=
    fun B => one_sided_limit p e α S r φ symm hn hg (projectedRestriction S' r' ψ B)
      (fun A => pairEval L A B) (fun A => pairEval L A ∅)
      (fun A => (hj A B).trans (joint_entropy_exchange p symm _ _)) h₁
  have h := channel_basis_difference hl hi hc hd
  simp only [h₁,h₂] at h
  exact h ha hb b₁ b₂

end
end Entropy
