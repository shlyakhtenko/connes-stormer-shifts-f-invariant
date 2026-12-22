import Entropy.Matrix.CenteredWords

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {G H : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H)

theorem centered_site_action (hΩ : ‖Ω‖ = 1)
    (hc : ∀ x y, x ≠ y → W x ≤ (W y).commutant) (hn : N ≤ (sitesJoin W V).commutant)
    (x : G) (hx : x ∈ V) (a : H →L[ℂ] H) (ha : a ∈ W x) :
    Set.MapsTo a (centeredSpan W Ω V N : Set H) (centeredSpan W Ω V N : Set H) := by
  intro v hv
  change a v ∈ centeredSpan W Ω V N
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ _ hv
  | mem v h =>
    obtain ⟨F,hF,b,hb,q,hq,rfl⟩ := h
    have he := mem_commutant_iff.mp (hn hq) a ((sitesJoin_le W).mp le_rfl x hx ha)
    rw [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply a]
    by_cases h : x ∈ F
    · obtain ⟨u,hu,_,c,hc',rfl⟩ := centered_extract W Ω hc hb x h
      rw [← mul_assoc]
      exact centered_step W Ω N hΩ hc' (fun _ h => hF (Finset.mem_of_mem_erase h))
        hx (Finset.notMem_erase _ _) ((W x).mul_mem ha hu) hq
    exact centered_step W Ω N hΩ hb hF hx h ha hq

theorem centered_contains_orbit (hΩ : ‖Ω‖ = 1)
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant) (hn : N ≤ (sitesJoin W V).commutant)
    (a : (N ⊔ sitesJoin W V).toStarSubalgebra) :
    a.val Ω ∈ (centeredSpan W Ω V N).topologicalClosure := by
  let D := (centeredSpan W Ω V N).topologicalClosure
  have hc : IsClosed (D : Set H) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace D := hc.completeSpace_coe
  have hp (B : VonNeumannAlgebra H)
      (h : ∀ a ∈ B, Set.MapsTo a (centeredSpan W Ω V N : Set H) (centeredSpan W Ω V N : Set H)) :
      D.starProjection ∈ B.commutant := by
    have hi (a) (ha : a ∈ B) : Set.MapsTo a (D : Set H) (D : Set H) :=
      (h a ha).closure a.continuous
    apply mem_commutant_iff.mpr
    intro a ha
    ext w
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hi a ha (Submodule.starProjection_apply_mem _ w)
    intro z hz
    change ⟪a w - a (D.starProjection w),z⟫_ℂ = 0
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.starProjection_inner_eq_zero _ _ (hi _ (B.toStarSubalgebra.star_mem' ha) hz)
  let L : VonNeumannAlgebra H := {
    toStarSubalgebra := StarSubalgebra.centralizer ℂ {D.starProjection}
    centralizer_centralizer' := by simp }
  have hl (B : VonNeumannAlgebra H) (h : D.starProjection ∈ B.commutant) : B ≤ L := by
    intro a ha
    change a ∈ StarSubalgebra.centralizer ℂ {D.starProjection}
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ rfl
    have he := (mem_commutant_iff.mp h a ha).symm
    exact ⟨he,by rw [(isSelfAdjoint_starProjection D).star_eq]; exact he⟩
  have hle : N ⊔ sitesJoin W V ≤ L := by
    apply sup_le _ ((sitesJoin_le W).mpr fun x hx => hl _ (hp _
      (centered_site_action W Ω V N hΩ hs hn x hx)))
    apply hl N (hp N _)
    intro a ha v hv
    change a v ∈ centeredSpan W Ω V N
    induction hv using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ _ hv
    | mem v h =>
      obtain ⟨F,hF,b,hb,q,hq,rfl⟩ := h
      exact Submodule.subset_span ⟨F,hF,b,hb,a*q,N.mul_mem ha hq,rfl⟩
  have he : D.starProjection Ω = Ω := by
    apply Submodule.starProjection_eq_self_iff.mpr
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨∅,by simp,1,CenteredWord.empty,1,N.one_mem,rfl⟩
  have h := ((StarSubalgebra.mem_centralizer_iff ℂ (s := {D.starProjection})).mp (hle a.property)
    D.starProjection (Set.mem_singleton _)).1
  apply Submodule.starProjection_eq_self_iff.mp
  change D.starProjection (a.val Ω) = a.val Ω
  rw [← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.mul_apply,he]

theorem centered_dense (hΩ : ‖Ω‖ = 1)
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant) (hn : N ≤ (sitesJoin W V).commutant)
    (hd : DenseRange (fun a : (N ⊔ sitesJoin W V).toStarSubalgebra => a.val Ω)) :
    Dense (centeredSpan W Ω V N : Set H) := by
  intro v
  refine closure_minimal ?_ isClosed_closure (hd v)
  rintro _ ⟨a,rfl⟩
  exact centered_contains_orbit W Ω V N hΩ hs hn a

end
end Entropy
