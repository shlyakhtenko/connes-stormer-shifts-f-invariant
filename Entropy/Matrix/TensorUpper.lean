import Entropy.Matrix.BlockMarginal
import Entropy.Matrix.LiftedUpper
import Entropy.Matrix.ShiftChart

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Matrix
variable [Nontrivial H] {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Nonempty I] {T M : AlgebraData} [Nontrivial T] [Nontrivial M]

set_option maxHeartbeats 1200000 in
theorem tensor_abelian_upper (S : TensorSystem (FreeGroup ι) T)
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
    (w : ∀ A, Matrix (Config A I) (Config A I) ℂ ≃⋆ₐ[ℂ] S.block A)
    (q d : I → ℝ) (hq : ∑ i, q i = 1) (hd : ∀ i, 0 < d i)
    (m : ModularModel (vnData (normalClosure π)) H)
    (ha : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (hn : ‖m.ξ‖ = 1) (hc : DenseRange (fun x => π x m.ξ))
    (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
    (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hr : ∀ a, ρ a ∈ stateCentralizer (normalClosure π) m.ξ)
    (hi : Function.Injective ρ)
    (ho : ∀ x ∈ stateCentralizer (normalClosure π) m.ξ, ∃ a, ρ a = x)
    (β : FreeGroup ι →* (vnData (normalClosure π) ≃⋆ₐ[ℂ] vnData (normalClosure π)))
    (e : M →⋆ₐ[ℂ] (vnData (normalClosure π)).carrier)
    (he : ∀ g a, β g (e a) = e (α g a)) (hv : ∀ a, (e a).val = ρ a)
    (hinv : ∀ g a b, (modularPair m).form (β g a) (β g b) = (modularPair m).form a b)
    (hcov : ∀ g x, normalInclusion π (S.shift g x) = β g (normalInclusion π x))
    (hj : ∀ A i k, S.incl A (w A (single i k 1)) =
      tensorWord (localUnits S.site S.commute (baseHom S b)) i k)
    (hJ : ∀ A X, m.J (π (S.incl A (w A X)) m.ξ) =
      π (S.incl A (w A (weightedStar (blockWeight d) X))) m.ξ)
    (hp : ∀ A (i k : Config A I), ⟪m.ξ,π (S.incl A (w A (single i k 1))) m.ξ⟫_ℂ =
      if i = k then ∏ t : A, (q (i t) : ℂ) else 0) :
    abelianInvariant α (fun a => vecForm m.ξ (ρ a)) ≤ (spectralSum q : EReal) := by
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let units := localUnits S.site S.commute (baseHom S b)
  have hj' (A) (i k : Config A I) : j A (single i k 1) = tensorWord units i k := hj A i k
  have hJ' (A) (X) : m.J (π (j A X) m.ξ) =
      π (j A (weightedStar (blockWeight d) X)) m.ξ := hJ A X
  have hd' : Dense (⋃ A, Set.range (j A)) := by
    apply S.dense.mono
    intro t ht
    obtain ⟨A,x,rfl⟩ := Set.mem_iUnion.mp ht
    refine Set.mem_iUnion.mpr ⟨A,(w A).symm x,?_⟩
    change S.incl A (w A ((w A).symm x)) = _
    rw [(w A).apply_symm_apply]
  have hne := fun i => (hd i).ne'
  have htest := spectral_test π d hne j m ha hJ' hd'
  have hsur := product_commutant π d hne j m ha hJ' units hj' hd' hc
  have hcopy := central_copy π d hd j m ha hJ' hd' hc
  let φ : Channel T (vnData (normalClosure π)) := homChannel (normalInclusion π)
  obtain ⟨_,u,_,hu,ht⟩ := full_chart_units S b φ β hcov
  let g := fun A => π.comp (j A)
  have hunit (A) (i k : Config A I) :
      (u.ch A (single i k 1)).val = siteUnit (g A) i k := by
    rw [hu]
    change π (tensorWord units i k) = π (j A (single i k 1))
    rw [hj']
  apply sSup_le
  rintro _ ⟨K,fk,dk,P,hP,rfl⟩
  exact lifted_upper ρ α P m ha hr hi ho hP (closure_cyclic π m hc) htest hsur β e he hv hcopy
    (leftSites S π) (site_is_matrix S π b) (left_sites_commute S π) (sites_full S π)
    u hinv ht g (fun A => block_represents S π A (w A)) hunit hn (spectralSum q)
    (fun A => block_marginal A q hq (g A) m.ξ hn (hp A))

end
end Entropy
