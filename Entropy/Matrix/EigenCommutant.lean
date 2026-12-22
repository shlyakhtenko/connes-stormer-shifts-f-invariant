import Entropy.Matrix.EigenPositive
import Entropy.Matrix.MirrorAction

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (m : ModularModel (vnData M) H)
  (ha : ∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x)
  (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H))

include ha hd in
theorem mirror_state_eigen {a : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hx : stateEigen M m.ξ (c^2) a) :
    stateEigen M.commutant m.ξ (c^2) (mirror m a) := by
  refine ⟨mirror_commutes m ha a hx.1,?_⟩
  intro b hb
  have hv := spectral_conjugation m ha hd hc hx
  have hw : m.J (a m.ξ) = (c : ℂ)⁻¹ • star a m.ξ := by
    have h := spectral_conjugation m ha hd (inv_pos.mpr hc) (reciprocal_eigen M m.ξ hc hx)
    rwa [star_star,Complex.ofReal_inv] at h
  have he : star a (b m.ξ) = b (star a m.ξ) :=
    DFunLike.congr_fun (mem_commutant_iff.mp hb _ (M.toStarSubalgebra.star_mem' hx.1)) m.ξ
  change ⟪m.ξ,mirror m a (b m.ξ)⟫_ℂ = _ * ⟪m.ξ,b (mirror m a m.ξ)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ← mirror_star,mirror_apply,mirror_apply,m.fixed,hv,hw,map_smul,inner_smul_left,
    Complex.conj_ofReal,inner_smul_right,← ContinuousLinearMap.adjoint_inner_right a,
    ← ContinuousLinearMap.star_eq_adjoint,he,Complex.ofReal_pow]
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

include ha hd in
theorem commutant_eigen_state : eigenSpanState M.commutant m.ξ := by
  refine ⟨m.norm,Dense.mono (show (Submodule.span ℂ (spectralVectors m) : Set H) ⊆
    (Submodule.span ℂ (eigenVectors M.commutant m.ξ) : Set H) from Submodule.span_le.mpr ?_) hd⟩
  rintro _ ⟨a,hm,c,hc,hj,rfl⟩
  have he := modular_eigen m ha a hm c hj
  have hk := mirror_state_eigen m ha hd (inv_pos.mpr hc) (reciprocal_eigen M m.ξ hc he)
  have hz : (c : ℂ)⁻¹ • mirror m (star a) m.ξ = a m.ξ := by
    rw [mirror_apply,m.fixed,hj,inv_smul_smul₀ (by exact_mod_cast hc.ne')]
  rw [← hz]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,inv_pos.mpr hc,hk,rfl⟩)

include ha hd in
theorem eigen_mirror_iff (b : H →L[ℂ] H) : mirror m b ∈ M ↔ b ∈ M.commutant := by
  constructor
  · intro h
    simpa only [mirror_invol] using mirror_commutes m ha _ h
  intro hb
  let h := commutant_eigen_state m ha hd
  let n := eigenModel M.commutant m.ξ h
  have hs : realizesEigenState M.commutant m.ξ n := eigen_model_spec _ _ h
  obtain ⟨hξ,hact,hden⟩ := hs
  have heq (z : H) : n.J z = m.J z := by
    have h₁ := anti_continuous n.J n.anti
    have h₂ := anti_continuous m.J m.anti
    refine closure_minimal (s := (Submodule.span ℂ (spectralVectors m) : Set H))
      (t := {w | n.J w = m.J w}) ?_ (isClosed_eq h₁ h₂) (hd z)
    intro w hw
    change n.J w = m.J w
    induction hw using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add,map_add,hu,hv]
    | smul _ _ _ hu => rw [map_smulₛₗ,map_smulₛₗ,hu]
    | mem _ hw =>
      obtain ⟨a,hm,c,hc,hj,rfl⟩ := hw
      have hk := mirror_state_eigen m ha hd hc (modular_eigen m ha a hm c hj)
      have ht := spectral_conjugation n hact hden hc (a := mirror m a) (hξ.symm ▸ hk)
      rw [hξ,← mirror_star,mirror_apply,mirror_apply,m.fixed,hj,map_smulₛₗ,
        Complex.conj_ofReal] at ht
      exact smul_right_injective H (show (c : ℂ) ≠ 0 by exact_mod_cast hc.ne') ht
  have he : mirror n b = mirror m b := by
    ext z
    rw [mirror_apply,mirror_apply,heq,heq]
  rw [← he]
  exact (commutant_commutant M).le (mirror_commutes n hact b hb)

include ha hd in
theorem eigen_commutant_range :
    mirror m '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)) := by
  ext b
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact mirror_commutes m ha x hx
  intro hb
  exact ⟨_,(eigen_mirror_iff m ha hd b).mpr hb,mirror_invol m b⟩

end
end Entropy
