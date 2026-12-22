import Entropy.Matrix.CyclicSupport
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace Entropy
open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An increasing family of subspaces containing the cyclic vector exhausts H
if every site preserves it once the site belongs to the finite set. -/
theorem cyclic_subspaces [DecidableEq G] (Ω : H) (W : G → VonNeumannAlgebra H)
    (Q : VonNeumannAlgebra H)
    (hd : DenseRange (fun a : (Q ⊔ sitesJoin W Set.univ).toStarSubalgebra => a.val Ω))
    (E : Finset G → Submodule ℂ H) [∀ K, (E K).HasOrthogonalProjection]
    (hm : Monotone E) (ho : ∀ K, Ω ∈ E K)
    (hq : ∀ a ∈ Q, ∀ K, Set.MapsTo a (E K : Set H) (E K : Set H))
    (hw : ∀ i, ∀ a ∈ W i, ∀ K, i ∈ K → Set.MapsTo a (E K : Set H) (E K : Set H)) :
    ∀ x, Tendsto (fun K => (E K).starProjection x) atTop (𝓝 x) := by
  let D := (⨆ K, E K).topologicalClosure
  have hc : IsClosed (D : Set H) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace D := hc.completeSpace_coe
  have hi (a : H →L[ℂ] H) (ha : ∀ K, ∃ L, Set.MapsTo a (E K : Set H) (E L : Set H)) :
      Set.MapsTo a (D : Set H) (D : Set H) := by
    apply Set.MapsTo.closure _ a.continuous
    intro x hx
    obtain ⟨K,hK⟩ := (Submodule.mem_iSup_of_directed E hm.directed_le).mp hx
    obtain ⟨L,hL⟩ := ha K
    exact Submodule.mem_iSup_of_mem L (hL hK)
  have hp (N : VonNeumannAlgebra H)
      (hn : ∀ a ∈ N, ∀ K, ∃ L, Set.MapsTo a (E K : Set H) (E L : Set H)) :
      D.starProjection ∈ N.commutant := by
    apply mem_commutant_iff.mpr
    intro a ha
    ext w
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hi a (hn a ha) (Submodule.starProjection_apply_mem _ w)
    intro z hz
    change ⟪a w - a (D.starProjection w),z⟫_ℂ = 0
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.starProjection_inner_eq_zero _ _
      (hi _ (hn _ (N.toStarSubalgebra.star_mem' ha)) hz)
  let L : VonNeumannAlgebra H := {
    toStarSubalgebra := StarSubalgebra.centralizer ℂ {D.starProjection}
    centralizer_centralizer' := by simp }
  have hl (N : VonNeumannAlgebra H) (h : D.starProjection ∈ N.commutant) : N ≤ L := by
    intro a ha
    change a ∈ StarSubalgebra.centralizer ℂ {D.starProjection}
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ rfl
    have he := (mem_commutant_iff.mp h a ha).symm
    exact ⟨he,by rw [(isSelfAdjoint_starProjection D).star_eq]; exact he⟩
  have hle : Q ⊔ sitesJoin W Set.univ ≤ L := by
    apply sup_le (hl Q (hp Q (fun a ha K => ⟨K,hq a ha K⟩)))
    apply (sitesJoin_le W).mpr
    intro i _
    apply hl _ (hp _ _)
    intro a ha K
    exact ⟨insert i K,fun z hz => hw i a ha _ (Finset.mem_insert_self _ _)
      (hm (Finset.subset_insert i K) hz)⟩
  have hΩ : D.starProjection Ω = Ω := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem ∅ (ho ∅)))
  have ht : ⊤ ≤ D := by
    intro x _
    refine closure_minimal ?_ hc (hd x)
    rintro _ ⟨a,rfl⟩
    have he := ((StarSubalgebra.mem_centralizer_iff ℂ (s := {D.starProjection})).mp (hle a.property)
      D.starProjection (Set.mem_singleton _)).1
    apply Submodule.starProjection_eq_self_iff.mp
    change D.starProjection (a.val Ω) = a.val Ω
    rw [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.mul_apply,hΩ]
  exact fun x => Submodule.starProjection_tendsto_self E hm x ht

end
end Entropy
