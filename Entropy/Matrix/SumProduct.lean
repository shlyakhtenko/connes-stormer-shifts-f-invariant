import Entropy.Matrix.SumEigenbasis
import Entropy.Matrix.FiniteSiteLaw

namespace Entropy
open Matrix MeasureTheory Finset
open scoped ComplexOrder
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
  (d : α → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  (p : α → ℝ) (D : ∀ a, Density (d a))

theorem sum_site_law [MeasurableSpace (Σ a, d a)] [MeasurableSingletonClass (Σ a, d a)]
    (hp : ∀ a, 0 < p a) (ht : ∑ a, p a = 1) (hd : ∀ a, (D a).matrix.PosDef) :
    ∃ ν : Measure (Σ a, d a), IsProbabilityMeasure ν ∧
      (∀ i, 0 < ν.real {i}) ∧ (∀ i, ν.real {i} = sumWeights d p D i) ∧
      (∀ a, (∑ i : Σ b, d b, if i.1 = a then ν.real {i} else 0) = p a) ∧
      spectralSum (fun i => ν.real {i}) = spectralSum p + ∑ a, p a * vonEntropy (D a) := by
  have hq (i : Σ a, d a) : 0 < sumWeights d p D i :=
    mul_pos (hp i.1) ((hd i.1).eigenvalues_pos i.2)
  obtain ⟨ν,hν,h⟩ := finite_site_law _ hq (sum_weights_total d p D ht)
  refine ⟨ν,hν,fun i => (h i).symm ▸ hq i,h,?_,?_⟩
  · intro a
    rw [Fintype.sum_sigma,sum_eq_single a]
    · simp only [if_true,h,sumWeights,← mul_sum]
      rw [weights_sum (D a),mul_one]
    · intro b _ hb
      simp [hb]
    · simp
  · rw [show (fun i => ν.real {i}) = sumWeights d p D from funext h]
    exact sum_weights_entropy d p D

variable {G : Type} [Group G] [DecidableEq G] {T : AlgebraData} [Nontrivial T]
  [Nonempty (Σ a, d a)] (S : TensorSystem G T)
  (b : Matrix (Σ a, d a) (Σ a, d a) ℂ ≃⋆ₐ[ℂ] S.base)

theorem sum_product_state (ω : T →L[ℂ] ℂ) (h1 : ω 1 = 1)
    (hp : ∀ A (i k : Config A (Σ a, d a)),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if i = k then configMass (fun j => (sumWeights d p D j : ℂ)) i else 0)
    (A : Finset G) (X : G → sumAlgebra d) :
    ω (A.noncommProd (fun g => S.site g (b (blockEmbed d (sumEigenEquiv d D (X g)))))
      (fun i _ j _ hij => S.commute i j hij _ _)) =
      ∏ g ∈ A, sumState d p D (X g) := by
  rw [product_site_state S b ω _ hp h1]
  exact prod_congr rfl (fun g _ => sum_state_coordinates d p D (X g))

end
end Entropy
