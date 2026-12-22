import Entropy.Matrix.MirrorStandard

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {G H I : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H) (X Y : I → H →L[ℂ] H) (supp : I → Finset G)
  (h : MirrorSwaps W Ω V N X Y supp) (hΩ : ‖Ω‖ = 1)
  (hd : DenseRange (fun a : (N ⊔ sitesJoin W V).toStarSubalgebra => a.val Ω))
include h hΩ hd

theorem full_mirror_projection {J : Type} (L D : J → H →L[ℂ] H)
    (A : Set G) (ha : A ⊆ V) (hi : A.Infinite) (S : Set J)
    (hl : ∀ j ∈ S, L j ∈ (sitesJoin W V).commutant)
    (hn : ∀ j ∈ S, L j ∈ N.commutant)
    (hr : ∀ j ∈ S, D j ∈ sitesJoin W A)
    (hm : ∀ j ∈ S, L j Ω = D j Ω)
    (ht : ∀ i, ↑(supp i) ⊆ A → ∃ j ∈ S, X i = L j ∧ Y i = D j) :
    mirrorProjection L D S = localMirror X Y supp A := by
  suffices he : mirrorSpace L D S = mirrorSpace X Y {i | ↑(supp i) ⊆ A} by
    unfold localMirror mirrorProjection
    congr 1
  apply le_antisymm
  · intro v hv i hi'
    obtain ⟨j,hj,hx,hy⟩ := ht i hi'
    rw [hx,hy]
    exact hv j hj
  let p := localMirror X Y supp
  have hp := localMirror_projection X Y supp
  have hu := mirror_site_motions W Ω V N X Y supp h
  have hle : centeredSpan W Ω V N ≤ (mirrorSpace L D S).comap (p A).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hF,b,hb,q,hq,rfl⟩
    change p A (q (b Ω)) ∈ mirrorSpace L D S
    have he := centered_excitation W Ω V N p h.sites hp hu hF hb hq A ha hi
    by_cases hf : Disjoint (↑F : Set G) A
    · rw [he.1 hf]
      intro j hj
      have hq' := vn_commute_flip h.comm (sitesJoin_mono W ha (hr j hj))
      have hb' := centered_inside W Ω hb
      have hk := sitesJoin_commute W h.sites hf.symm (hr j hj)
      rw [← ContinuousLinearMap.mul_apply,← mem_commutant_iff.mp (hn j hj) q hq,
        ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (L j),
        ← mem_commutant_iff.mp (hl j hj) b (sitesJoin_mono W hF hb'),ContinuousLinearMap.mul_apply,
        hm j hj,← ContinuousLinearMap.mul_apply (D j) q,← mem_commutant_iff.mp hq' q hq,
        ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (D j) b,
        ← mem_commutant_iff.mp hk b hb',ContinuousLinearMap.mul_apply]
    obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp hf
    rw [he.2 x hx hx']
    exact Submodule.zero_mem _
  intro v hv
  have he : p A v = v := Submodule.starProjection_eq_self_iff.mpr hv
  rw [← he]
  exact closure_minimal (show (centeredSpan W Ω V N : Set H) ⊆
    (p A) ⁻¹' (mirrorSpace L D S : Set H) from hle)
    ((mirror_closed L D S).preimage (p A).continuous) (centered_dense W Ω V N hΩ h.sites h.comm hd v)

end
end Entropy
