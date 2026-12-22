import Entropy.Matrix.AtomicCoordinates
import Entropy.Matrix.FiniteBernoulli

namespace Entropy
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {A : AlgebraData} {I : Type} [Fintype I] [DecidableEq I]
  (φ : A →ₚ[ℂ] ℂ) (p : I → ℝ)

theorem matrix_corner_eval (X : Matrix I I ℂ) (i : I) :
    single i i 1 * X * single i i 1 = X i i • single i i 1 := by
  ext j k
  by_cases h : i = k
  · subst k
    rw [Matrix.mul_single_apply_same]
    by_cases e : i = j
    · subst j; simp
    · simp [Matrix.mul_apply,e]
  · simp [Matrix.mul_apply,Matrix.single_apply,h]

theorem entropy_in_coordinates (f : A →⋆ₐ[ℂ] Matrix I I ℂ) (hi : Function.Injective f)
    (P : I → A) (he : ∀ i, f (P i) = single i i 1)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ x, φ x = ∑ i, (p i : ℂ) * f x i i) :
    baseStateEntropy A φ = spectralSum p := by
  let w (i : I) : A →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp f.toLinearMap
  refine coordinates_entropy (A := A) (φ := φ) (p := p)
    ⟨P,w,?_,?_,?_,?_,?_,?_,?_,?_,hs⟩ hp
  · intro i h
    have ht := he i
    rw [h,map_zero] at ht
    simpa using congrArg (fun X : Matrix I I ℂ => X i i) ht
  · intro i
    apply hi
    rw [map_star,he]
    simp [star_eq_conjTranspose]
  · intro i
    apply hi
    rw [map_mul,he,single_mul_single_same,one_mul]
  · apply hi
    rw [map_sum,map_one]
    simp_rw [he]
    exact Matrix.sum_single_one
  · intro i
    change f 1 i i = 1
    rw [map_one,Matrix.one_apply_eq]
  · intro i x
    change 0 ≤ f (star x * x) i i
    rw [map_mul,map_star]
    exact (posSemidef_conjTranspose_mul_self (f x)).diag_nonneg
  · intro i x
    apply hi
    rw [map_mul,map_mul,map_smul,he]
    exact matrix_corner_eval _ _
  · intro i
    rw [hs,he,sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (d : κ → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  (w : κ → ℝ) (D : ∀ a, Density (d a))

theorem intrinsic_sum_entropy (e : (sumAlgebra d).carrier ≃⋆ₐ[ℂ] A)
    (hw : ∀ a, 0 < w a) (hs : ∀ X, φ (e X) = sumState d w D X) :
    baseStateEntropy A φ = spectralSum w + ∑ a, w a * vonEntropy (D a) := by
  let u := e.symm.trans (sumEigenEquiv d D)
  let f := (blockEmbed d).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) u)
  have hi : Function.Injective f := by
    intro x y h
    have hh : blockEmbed d (u x) = blockEmbed d (u y) := h
    apply u.injective
    funext a
    ext i j
    exact (blockDiagonal'_apply_eq (u x) a i j).symm.trans
      ((congrArg (fun M => M (Sigma.mk a i) (Sigma.mk a j)) hh).trans
        (blockDiagonal'_apply_eq (u y) a i j))
  rw [← sum_weights_entropy d w D]
  refine entropy_in_coordinates (A := A) φ (sumWeights d w D) f hi
    (fun i => u.symm (extractBlocks d (single i i 1))) ?_
    (fun i => mul_nonneg (hw _).le (weights_nonneg _ _)) ?_
  · intro i
    change blockEmbed d (u (u.symm _)) = _
    rw [u.apply_symm_apply,extract_pinch,pinch_single,if_pos rfl]
  · intro x
    exact (congrArg φ (e.apply_symm_apply x)).symm.trans
      ((hs (e.symm x)).trans (sum_state_coordinates d w D (e.symm x)).symm)

theorem bernoulli_base_entropy (B : Block) (ρ : B →ₚ[ℂ] ℂ)
    (h1 : ρ 1 = 1) (hf : ∀ x, 0 < x → 0 < ρ x)
    (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ c : ℝ, BernoulliValues (A := B.toAlgebraData) ρ ι (baseStateEntropy B.toAlgebraData ρ) c := by
  obtain ⟨n,k,e,q,F,_,hq,_,_,he,hv⟩ := finite_bernoulli_shift B ρ h1 hf ι
  rw [intrinsic_sum_entropy (A := B.toAlgebraData) ρ (fun i => Fin (k i)) q F e hq he]
  exact ⟨spectralSum q,hv⟩

end
end Entropy
