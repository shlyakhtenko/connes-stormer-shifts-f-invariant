import Entropy.Matrix.ProductModular
import Entropy.Matrix.FullShift

namespace Entropy
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {G I : Type} [DecidableEq G] (q : I → ℝ)

omit [DecidableEq G] in
theorem blockWeight_map (g : G ≃ G) (A : Finset G) (i : Config A I) :
    blockWeight q (mapConfig g A i) = blockWeight q i := by
  unfold blockWeight
  symm
  apply Fintype.prod_equiv (mapSite g A)
  intro t
  change q (i t) = q (i ((mapSite g A).symm (mapSite g A t)))
  rw [Equiv.symm_apply_apply]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : AlgebraData} [Fintype I] [DecidableEq I]
  (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (J : H →ₗ⋆[ℂ] H)

include hj in
theorem product_conjugation_covariant (hd : Dense (⋃ A, Set.range (j A)))
    (hc : DenseRange (fun x => π x ξ)) (hJ : Continuous J)
    (he : ∀ A X, J (π (j A X) ξ) = π (j A (weightedStar (blockWeight q) X)) ξ)
    (g : G ≃ G) (θ : T ≃⋆ₐ[ℂ] T) (hs : ∀ a i k, s.unit (g a) i k = θ (s.unit a i k))
    (U : H ≃ₗᵢ[ℂ] H) (hf : U ξ = ξ) (hu : ∀ x, U.conjStarAlgEquiv (π x) = π (θ x))
    (x : H) : U (J x) = J (U x) := by
  have hπ : Continuous π := by fun_prop
  have hw (A) (i k : Config A I) :
      J (π (tensorWord s i k) ξ) =
        ((blockWeight q k : ℂ) / blockWeight q i) • π (tensorWord s k i) ξ := by
    rw [← hj,he,weightedStar_single,map_one,mul_one,map_smul,hj,map_smul,
      ContinuousLinearMap.smul_apply]
  have ht (A) (i k : Config A I) :
      U (π (tensorWord s i k) ξ) = π (tensorWord s (mapConfig g A i) (mapConfig g A k)) ξ := by
    rw [tensorWord_shift s g θ hs,← hu,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show U.symm ξ = ξ from U.symm_apply_eq.mpr hf.symm]
  refine hc.induction_on (p := fun v => U (J v) = J (U v)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine hd.denseRange_val.induction_on
    (p := fun b => U (J (π b ξ)) = J (U (π b ξ))) a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨b,hb⟩
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hb
  dsimp only
  clear hb
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,ContinuousLinearMap.add_apply,hx,hy]
  | h_std_basis i k z =>
    have hz : j A (single i k z) = z • tensorWord s i k := by
      rw [← hj,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,ContinuousLinearMap.smul_apply,map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,
      hw,map_smul,ht,ht,hw,blockWeight_map,blockWeight_map]

end
end Entropy
