import Entropy.Matrix.MirrorProjection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Matrix
variable {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  (q : I → ℝ) (hq : ∀ i, q i ≠ 0)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (s : ModularModel (vnData (normalClosure π)) H)
  (hs : ∀ (a : (normalClosure π).toStarSubalgebra) x, s.act a x = a.val x)
  (he : ∀ A X, s.J (π (j A X) s.ξ) = π (j A (weightedStar (blockWeight q) X)) s.ξ)


  (units : SiteUnits G I T) (hj : ∀ A i k, j A (single i k 1) = tensorWord units i k)
  (hd : Dense (⋃ A, Set.range (j A))) (hc : DenseRange (fun x => π x s.ξ))

include hc in
theorem closure_cyclic : DenseRange (fun a : (normalClosure π).toStarSubalgebra => a.val s.ξ) := by
  intro u
  apply closure_mono _ (hc u)
  rintro _ ⟨x,rfl⟩
  exact ⟨normalInclusion π x,rfl⟩

include hs he hq hj hd hc in
theorem product_commutant (x : H →L[ℂ] H) (hx : x ∈ (normalClosure π).commutant) :
    mirror s x ∈ normalClosure π := by
  refine mirror_surjective s hs (closure_cyclic π s hc) ?_ x hx
  intro u w ε hε
  have hπ : Continuous π := by fun_prop
  have hr := hc.comp hd.denseRange_val (by fun_prop)
  obtain ⟨⟨a,ha⟩,hu⟩ := hr.exists_dist_lt u hε
  obtain ⟨⟨b,hb⟩,hw⟩ := hr.exists_dist_lt w hε
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨B,Y,rfl⟩ := Set.mem_iUnion.mp hb
  let C := A ∪ B
  let f : Matrix (Config C I) (Config C I) ℂ →ₗ[ℂ] H := {
    toFun Z := π (j C Z) s.ξ
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  let V := LinearMap.range f
  letI : FiniteDimensional ℂ V := by unfold V; infer_instance
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  refine ⟨V,Submodule.HasOrthogonalProjection.ofCompleteSpace V,?_,?_,?_,?_⟩
  · rintro _ ⟨Z,rfl⟩
    refine ⟨π (j C Z),(normalInclusion π _).property,rfl,star Z,?_⟩
    change π (j C (star Z)) s.ξ = star (π (j C Z)) s.ξ
    rw [map_star,map_star]
  · rintro _ ⟨Z,rfl⟩
    exact ⟨_,(he C Z).symm⟩
  · obtain ⟨Z,hz,_⟩ := enlarge_weighted q hq units j hj
      (show A ⊆ C from Finset.subset_union_left) X
    refine ⟨π (j A X) s.ξ,⟨Z,?_⟩,?_⟩
    · change π (j C Z) s.ξ = _
      rw [hz]
    rw [← dist_eq_norm]
    exact hu
  · obtain ⟨Z,hz,_⟩ := enlarge_weighted q hq units j hj
      (show B ⊆ C from Finset.subset_union_right) Y
    refine ⟨π (j B Y) s.ξ,⟨Z,?_⟩,?_⟩
    · change π (j C Z) s.ξ = _
      rw [hz]
    rw [← dist_eq_norm]
    exact hw

end
end Entropy
