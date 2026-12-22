import Entropy.Matrix.ProductConjugation
import Entropy.Matrix.NormalAction

namespace Entropy
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (J : H →ₗ⋆[ℂ] H)

omit [CompleteSpace H] in
theorem anti_continuous (ha : ∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ) :
    Continuous J := by
  suffices Isometry J from this.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow]
  erw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J (x-y)),
    ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x-y),ha]

theorem conjugation_closure (hc : Continuous J) (hi : ∀ x, J (J x) = x)
    (h : ∀ a b x, π a (J (π b (J x))) = J (π b (J (π a x))))
    (a b : H →L[ℂ] H) (ha : a ∈ normalClosure π) (hb : b ∈ normalClosure π) (x : H) :
    a (J (b (J x))) = J (b (J (a x))) := by
  let K (u : H →L[ℂ] H) : H →L[ℂ] H := {
    toFun := fun v => J (u (J v))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    cont := by fun_prop }
  change a ∈ ((representationCommutant π).commutant : Set (H →L[ℂ] H)) at ha
  change b ∈ ((representationCommutant π).commutant : Set (H →L[ℂ] H)) at hb
  rw [VonNeumannAlgebra.coe_commutant,Set.mem_centralizer_iff] at ha hb
  have hm (u : T) : K (π u) ∈ representationCommutant π := by
    rw [commutant_iff]
    exact fun t => ContinuousLinearMap.ext (h t u)
  have hn : K b ∈ representationCommutant π := by
    rw [commutant_iff]
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have he := DFunLike.congr_fun (hb _ (hm u)) (J v)
    change J (π u (J (b (J v)))) = b (J (π u (J (J v)))) at he
    simpa only [hi] using congrArg J he
  exact DFunLike.congr_fun (ha _ hn).symm x

variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  (q : I → ℝ) (hq : ∀ i, q i ≠ 0) (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k) (ξ : H)

include hq hj in
theorem product_commutation (hd : Dense (⋃ A, Set.range (j A)))
    (hc : DenseRange (fun x => π x ξ)) (hJ : Continuous J)
    (he : ∀ A X, J (π (j A X) ξ) = π (j A (weightedStar (blockWeight q) X)) ξ)
    (a b : T) (x : H) :
    π a (J (π b (J x))) = J (π b (J (π a x))) := by
  have hπ : Continuous π := by fun_prop
  have hl (A) (X Y Z : Matrix (Config A I) (Config A I) ℂ) :
      π (j A X) (J (π (j A Y) (J (π (j A Z) ξ)))) =
        J (π (j A Y) (J (π (j A X) (π (j A Z) ξ)))) := by
    have hm (U V) : π (j A U) (π (j A V) ξ) = π (j A (U * V)) ξ := by
      rw [map_mul,map_mul,ContinuousLinearMap.mul_apply]
    simp only [hm,he,weightedStar_mul _ (blockWeight_ne q hq),
      weightedStar_invol _ (blockWeight_ne q hq),mul_assoc]
  refine hc.induction_on (p := fun v => π a (J (π b (J v))) = J (π b (J (π a v)))) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro c
  refine hd.denseRange_val.induction_on (p := fun t =>
    π a (J (π b (J (π t ξ)))) = J (π b (J (π a (π t ξ))))) c
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨t,ht⟩
  obtain ⟨C,Z,rfl⟩ := Set.mem_iUnion.mp ht
  refine hd.denseRange_val.induction_on₂ (p := fun u v =>
    π u (J (π v (J (π (j C Z) ξ)))) = J (π v (J (π u (π (j C Z) ξ)))))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ a b
  rintro ⟨u,hu⟩ ⟨v,hv⟩
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hu
  obtain ⟨B,Y,rfl⟩ := Set.mem_iUnion.mp hv
  let D := A ∪ B ∪ C
  obtain ⟨X',hx,_⟩ := enlarge_weighted q hq s j hj (show A ⊆ D from
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) X
  obtain ⟨Y',hy,_⟩ := enlarge_weighted q hq s j hj (show B ⊆ D from
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) Y
  obtain ⟨Z',hz,_⟩ := enlarge_weighted q hq s j hj (show C ⊆ D from Finset.subset_union_right) Z
  dsimp only
  rw [← hx,← hy,← hz]
  exact hl D X' Y' Z'

end
end Entropy
