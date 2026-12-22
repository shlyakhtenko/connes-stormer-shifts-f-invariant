import Entropy.Matrix.EigenRight

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

variable (J : H →ₗ⋆[ℂ] H)
  (hi : ∀ x, J (J x) = x) (ha : ∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ)
  (he : ∀ (a : H →L[ℂ] H) (c : ℝ), 0 < c → stateEigen M ξ (c^2) a →
    J (a ξ) = (c : ℂ)⁻¹ • star a ξ)
  (hd : Dense (Submodule.span ℂ (eigenVectors M ξ) : Set H))

variable (hf : J ξ = ξ)
include hi ha he hd hf in
theorem eigen_left {x b : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hx : stateEigen M ξ (c^2) x) (hb : b ∈ M) :
    J (b (J (x ξ))) = x (J (b ξ)) := by
  have h := congrArg J (eigen_commute M ξ J hi ha he hd hc hx hb ξ)
  simpa only [hf,hi] using h

include hi ha in
theorem anti_adjoint (b : H →L[ℂ] H) (x y : H) :
    ⟪x,J (b (J y))⟫_ℂ = ⟪J (star b (J x)),y⟫_ℂ := by
  have h := ha (J x) (b (J y))
  have k := ha (star b (J x)) (J y)
  rw [hi,← ContinuousLinearMap.adjoint_inner_right b,← ContinuousLinearMap.star_eq_adjoint] at h
  rw [hi] at k
  exact h.trans k.symm

local notation "K" => PiLp 2 (fun _ : Bool => H)

include hi ha he hd hf in
theorem eigen_commute_all {a b : H →L[ℂ] H} (ha' : a ∈ M) (hb : b ∈ M) (v : H) :
    a (J (b (J v))) = J (b (J (a v))) := by
  have hJ := anti_continuous J ha
  refine closure_minimal (s := (Submodule.span ℂ (eigenVectors M ξ) : Set H))
    (t := {z | a (J (b (J z))) = J (b (J (a z)))}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) (hd v)
  intro w hw
  change a (J (b (J w))) = J (b (J (a w)))
  induction hw using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add,hx,hy]
  | smul _ _ _ hx => simp [hx]
  | mem _ hw =>
    obtain ⟨x,c,hc,hx,rfl⟩ := hw
    apply eigen_ext M ξ hd
    intro y d hdp hy
    rw [anti_adjoint J hi ha b (y ξ) (a (x ξ)),
      eigen_left M ξ J hi ha he hd hf hc hx hb,
      eigen_left M ξ J hi ha he hd hf hdp hy (M.toStarSubalgebra.star_mem' hb)]
    let P := fun z : K => ⟪y ξ,a (x (J (z false)))⟫_ℂ = ⟪y (z true),a (x ξ)⟫_ℂ
    have hspan : (Submodule.span ℂ (eigenPairs M ξ) : Set K) ⊆ {z | P z} := by
      intro z hz
      change ⟪y ξ,a (x (J (z false)))⟫_ℂ = ⟪y (z true),a (x ξ)⟫_ℂ
      induction hz using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ hu hv =>
        simp only [PiLp.add_apply,map_add,inner_add_right,inner_add_left,hu,hv]
      | smul _ _ _ hu =>
        simp only [PiLp.smul_apply,map_smulₛₗ,RingHom.id_apply,inner_smul_right,inner_smul_left,hu]
      | mem _ hz =>
        obtain ⟨e,t,ht,he',rfl⟩ := hz
        have hk : J (star e ξ) = (t : ℂ) • e ξ := by
          rw [he _ _ (inv_pos.mpr ht) (reciprocal_eigen M ξ ht he'),star_star,
            Complex.ofReal_inv,inv_inv]
        have h := congrArg (fun u => ⟪y ξ,u⟫_ℂ)
          (eigen_commute M ξ J hi ha he hd ht he' ha' (x ξ))
        dsimp only at h
        rw [anti_adjoint J hi ha e (y ξ) (a (x ξ)),
          eigen_left M ξ J hi ha he hd hf hc hx he'.1,
          eigen_left M ξ J hi ha he hd hf hdp hy (M.toStarSubalgebra.star_mem' he'.1),hk] at h
        simpa [graphPair,slot_apply] using h
    have hp : IsClosed {z | P z} := isClosed_eq (by fun_prop) (by fun_prop)
    have hh : P (graphPair (b ξ) (J (star b ξ))) :=
      closure_minimal hspan hp (eigen_pair_mem M ξ J hi ha he hd hb)
    simpa [P,graphPair,slot_apply] using hh

end
end Entropy
