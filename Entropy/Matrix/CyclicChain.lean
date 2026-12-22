import Entropy.Matrix.SmallerRate

namespace Entropy
open Matrix VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 900000
attribute [local instance] vpGroup vpSpace
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [Nonempty J] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {A N C B : VonNeumannAlgebra H} (v : H)
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem cyclic_chain_difference (hf : representsFactor A f) (hg : representsFactor N g)
    (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)
    (a : Matrix I I ℂ) (b : Matrix J J ℂ) (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ i k, (star a * a) i k = siteTrace I (single i k 1))
    (hb : ∀ i k, (star b * b) i k = siteTrace J (single i k 1))
    (hw : ∀ i k, (star w * w) i k = siteTrace (I × J) (single i k 1))
    (hv : ‖v‖ = 1)
    (hcy : DenseRange (fun x : (A ⊔ N ⊔ C).toStarSubalgebra => x.val v))
    (hs : ∀ x ∈ A ⊔ N ⊔ C, x v = 0 → x = 0) :
    siteDivergence j v (A ⊔ N ⊔ C) - siteDivergence f v (A ⊔ (N ⊔ C)) =
      siteDivergence g v (N ⊔ C) := by
  have hi : N ⊔ C ≤ A ⊔ N ⊔ C := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have hm := trace_restriction_match v f g j hf hg hj ht h hc a b w ha hb hw hi
  have hd := trace_triple_rate v f j hf hj hv h hc a w ha hw hcy hs
  refine smaller_rate_unique _ _ _ v g hg hv (le_sup_right.trans hc) b hb hi hm ?_ _ hd
  intro X hx
  exact triple_action_surjective _ _ _
    (fun i : I × I => productVector f v a i.1 i.2)
    (fun i : (I × J) × (I × J) => productVector j v w i.1 i.2)
    (product_sum_vectors _ v f a) (product_sum_vectors _ v j w) hx

theorem factor_chain_cyclic_separating (hm : matrixFactor A) (hn : matrixFactor N)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant) (hv : ‖v‖ = 1)
    (hcy : DenseRange (fun x : (A ⊔ N ⊔ C).toStarSubalgebra => x.val v))
    (hs : ∀ x ∈ A ⊔ N ⊔ C, x v = 0 → x = 0) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  obtain ⟨I',fi,di,ni,f',hf⟩ := hm
  obtain ⟨J',fj,dj,nj,g',hg⟩ := hn
  obtain ⟨j',hj,ht⟩ := commuting_join h f' g' hf hg
  obtain ⟨a,ha⟩ := trace_root I'
  obtain ⟨b,hb⟩ := trace_root J'
  obtain ⟨w,hw⟩ := trace_root (I' × J')
  have he := cyclic_chain_difference v f' g' j' hf hg hj ht h hc a b w ha hb hw hv hcy hs
  have ha' : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  rw [factor_entropy_eq j' hj v hv hc,factor_entropy_eq g' hg v hv (le_sup_right.trans hc),
    factor_entropy_eq f' hf v hv ha']
  unfold traceConditional
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  linarith
end
end Entropy
