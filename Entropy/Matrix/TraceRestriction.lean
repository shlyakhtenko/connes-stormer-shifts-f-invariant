import Entropy.Matrix.CommonPartialTrace
import Entropy.Matrix.RestrictedPair

namespace Entropy
open Matrix VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 900000
attribute [local instance] vpGroup vpSpace
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {A N C B : VonNeumannAlgebra H} (v : H)
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem trace_restriction_match (hf : representsFactor A f) (hg : representsFactor N g)
    (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)
    (a : Matrix I I ℂ) (b : Matrix J J ℂ) (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ i k, (star a * a) i k = siteTrace I (single i k 1))
    (hb : ∀ i k, (star b * b) i k = siteTrace J (single i k 1))
    (hw : ∀ i k, (star w * w) i k = siteTrace (I × J) (single i k 1))
    (hi : N ⊔ C ≤ A ⊔ N ⊔ C) :
    MatchesRestriction (A ⊔ N ⊔ C) (N ⊔ C) (productPositive f v _ a)
      (productPositive j v _ w) (productPositive g v _ b) v hi := by
  have hm : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  have hp := product_factorizes f hf hm v a (siteTrace I) ha
  have hq := nested_trace_product f g hg j ht v hc (productForm j v w) (productForm g v b)
    (product_factorizes j hj hc v w (siteTrace _) hw)
    (product_factorizes g hg (le_sup_right.trans hc) v b (siteTrace J) hb)
  refine ⟨?_,?_,?_⟩
  · intro x
    change productForm f v a x.val = vecForm v x.val
    simpa only [map_one,one_mul,trace_one_site] using hp 1 x.val x.property
  · intro x
    change productForm j v w x.val = productForm g v b x.val
    simpa only [map_one,one_mul,trace_one_site] using hq 1 x.val x.property
  intro x
  obtain ⟨y,hy,he⟩ := common_partial_trace f hf hm _ _ _ _ hp hq x.val
    (by rw [← sup_assoc]; exact x.property)
  exact ⟨⟨y,hy⟩,fun z => he z.val z.property⟩
end
end Entropy
