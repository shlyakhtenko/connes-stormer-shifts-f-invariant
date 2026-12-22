import Entropy.Matrix.MatchedCorner
import Entropy.Matrix.CouplingTailCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The fixed-tail version of Lemma 6.4. Only one nonzero projection is needed. -/
theorem projected_corner [Nontrivial H] {I : Type} [Fintype I] [DecidableEq I]
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L)
    (hd : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (hx : stateEigen M ξ t x)
    (ht : t ≠ 0)
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hθ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (ho : oppositeCyclic N η)
    (A D : VonNeumannAlgebra K)
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hr : representsFactor A f) (hc : A ≤ D.commutant) (hj : A ⊔ D = N)
    (he : ∀ i j, ∃ s, stateEigen N η s (siteUnit f i j))
    (Y : (stateCentralizer N η).toStarSubalgebra → L →L[ℂ] L)
    (hm : ∀ a : (stateCentralizer M ξ).toStarSubalgebra, (θ a).val ∈ D →
      a.val ∈ unitary (H →L[ℂ] H) →
      Y (θ a) ∈ unitary (L →L[ℂ] L) ∧ (∀ z, π z*Y (θ a) = Y (θ a)*π z) ∧
      π ⟨a.val,((stateCentralizer_iff M ξ _).mp a.property).1⟩ Ω = Y (θ a) Ω)
    (hproj : mirrorProjection
      (fun a : (stateCentralizer M ξ).toStarSubalgebra =>
        π ⟨a.val,((stateCentralizer_iff M ξ _).mp a.property).1⟩)
      (fun a => Y (θ a)) {a | (θ a).val ∈ D} (π ⟨x,hx.1⟩ Ω) ≠ 0) :
    matchedCorner M ξ N η θ t := by
  obtain ⟨B,p,hb,hD,hp,hcomp⟩ := block_pullback (stateCentralizer M ξ) ξ N η θ
    f hθ ho A D hr hc hj he
  obtain ⟨hs,ha,hi,hc'⟩ := pulled_partition _ B N η θ f A D hr hc hb hD p hp
  let E := mirrorSpace
    (fun a : (stateCentralizer M ξ).toStarSubalgebra =>
      π ⟨a.val,((stateCentralizer_iff M ξ _).mp a.property).1⟩)
    (fun a => Y (θ a)) {a | (θ a).val ∈ D}
  let y := π ⟨x,hx.1⟩ Ω
  let w := E.starProjection y
  have hw : w ∈ E := Submodule.starProjection_apply_mem _ _
  have hne : ⟪y,w⟫_ℂ ≠ 0 := by
    have h : ⟪y-w,w⟫_ℂ = 0 := Submodule.starProjection_inner_eq_zero _ _ hw
    rw [inner_sub_left,sub_eq_zero] at h
    rw [h]
    exact inner_self_ne_zero.mpr hproj
  have hmatch : ∀ u : M.toStarSubalgebra, u.val ∈ B → u.val ∈ unitary (H →L[ℂ] H) →
      ∃ b ∈ unitary (L →L[ℂ] L), (∀ z, π z*b = b*π z) ∧ π u Ω = b Ω ∧ π u w = b w := by
    intro u hu hU
    let a : (stateCentralizer M ξ).toStarSubalgebra := ⟨u.val,hb hu⟩
    obtain ⟨hv,hcomm,hΩ⟩ := hm a (hD a hu) hU
    exact ⟨_,hv,hcomm,hΩ,hw a (hD a hu)⟩
  obtain ⟨z,hz,hz',hz''⟩ := coupling_average M B ξ π Ω w hd hφ hsep hb hx hne hmatch
  obtain ⟨i,j,v,hv,hv',hl,hr',hw',ha'⟩ := commuting_corner M B ξ ht hf hz hz' hz''
    (fun i => (p i).val) hs (fun i => (p i).property) ha hi hc' hcomp
  exact finish_corner M B ξ N η θ hθ hsep A D f hr hc hb hD p hp i j (he i j)
    (hcomp j) v hv hv' hl hr' hw' ha'

end
end Entropy
