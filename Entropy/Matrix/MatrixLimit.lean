import Entropy.Matrix.Pairing
import Entropy.Matrix.Bounds

namespace Entropy
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
local instance oppositeMatrixCStar (δ : Type) [Fintype δ] [DecidableEq δ] :
    CStarAlgebra (Matrix δ δ ℂ) := (fullMatrix δ).algebra

variable {ι κ β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype β] [DecidableEq β] [Nonempty ι] [Nonempty κ] [Nonempty β]

/-- Transpose identifies the opposite of a full matrix algebra with the same matrix algebra. -/
theorem opposite_channel (v : MatrixChannel β κ) :
    ∃ w : MatrixChannel β κ, ∀ Y : Matrix β β ℂ, w Y = (v Yᵀ)ᵀ := by
  obtain ⟨K,hK⟩ := kraus_representation v
  let T := fun t => ((K t)ᴴ)ᵀ
  have ht (Y : Matrix β β ℂ) : krausMap T Y = (v Yᵀ)ᵀ := by
    rw [hK,transpose_sum]
    change ∑ t, (T t)ᴴ * Y * T t = _
    apply Finset.sum_congr rfl
    intro t _
    have he : (T t)ᴴ = (K t)ᵀ := by
      ext i j
      simp [T]
    rw [he,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have h1 := ht 1
  rw [transpose_one,v.unital,transpose_one] at h1
  exact ⟨⟨{ toLinearMap := krausMap T, map_cstarMatrix_nonneg' := kraus_positive T },h1⟩,ht⟩

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (u : Channel (fullMatrix ι) M)

theorem pairing_processing (v : Channel (fullMatrix κ) M) (w : MatrixChannel β κ) :
    conditionalEntropy (jointDensity p u v) ≤
      conditionalEntropy (jointDensity p u (v.comp w)) := by
  obtain ⟨z,hz⟩ := opposite_channel w
  apply processed_bound z
  intro X Y
  rw [hz,pairing_trace]
  simpa only [transpose_transpose,channel_comp_apply] using pairing_trace p u (v.comp w) X Yᵀ

def matrixTestValues : Set ℝ :=
  {x | ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (_ : Nonempty γ)
    (w : Channel (fullMatrix γ) M), conditionalEntropy (jointDensity p u w) = x}

variable {D : Type} [Preorder D] [Nonempty D] {δ : D → Type}
  [∀ d, Fintype (δ d)] [∀ d, DecidableEq (δ d)] [∀ d, Nonempty (δ d)]
  (v : ∀ d, Channel (fullMatrix (δ d)) M)

/-- The approximating channels for a test may live on different finite sets. -/
theorem matrix_test_limit
    (nested : ∀ d e, d ≤ e → ∃ w : MatrixChannel (δ d) (δ e), (v e).comp w = v d)
    (approx : ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
      (w : Channel (fullMatrix γ) M), ∃ (I : Type) (l : Filter I) (d : I → D)
      (z : ∀ k, MatrixChannel γ (δ (d k))), l.NeBot ∧
      ∀ (X : Matrix ι ι ℂ) (Y : Matrix γ γ ℂ),
        Tendsto (fun k => p.form (u X) (v (d k) (z k Y))) l (𝓝 (p.form (u X) (w Y)))) :
    Tendsto (fun d => conditionalEntropy (jointDensity p u (v d))) atTop
      (𝓝 (sInf (matrixTestValues p u))) := by
  let d₀ := Classical.arbitrary D
  refine fixed_marginal_limit (marginalA (jointDensity p u (v d₀))) ?_ ?_ ?_
  · intro d e h
    obtain ⟨w,hw⟩ := nested d e h
    simpa only [hw] using pairing_processing p u (v e) w
  · intro d
    exact ⟨δ d,_,_,_,v d,rfl⟩
  · rintro x ⟨γ,fg,dg,ng,w,rfl⟩
    refine ⟨γ,fg,dg,jointDensity p u w,pairing_fixed_left p u w (v d₀),rfl,?_⟩
    obtain ⟨I,l,d,z,hl,h⟩ := approx γ w
    refine ⟨I,l,fun k => jointDensity p u ((v (d k)).comp (z k)),hl,?_,
      fun k => ⟨d k,pairing_processing p u (v (d k)) (z k)⟩⟩
    rintro ⟨i,j⟩ ⟨a,b⟩
    exact h (single a i 1) (single j b 1)

end
end Entropy
