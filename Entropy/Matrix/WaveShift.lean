import Entropy.Matrix.WaveSites

namespace Entropy
noncomputable section
variable {G I : Type} [Group G]

def reindexWave {Ω : Type} (e : Equiv.Perm Ω) : Wave Ω ≃ₗᵢ[ℂ] Wave Ω where
  toLinearEquiv := {
    toLinearMap := (cutPerm e Set.univ).toLinearMap
    invFun := cutPerm e.symm Set.univ
    left_inv v := by
      apply lp.ext
      funext i
      change cutPerm e.symm Set.univ (cutPerm e Set.univ v) i = v i
      simp [cutPerm_apply]
    right_inv v := by
      apply lp.ext
      funext i
      change cutPerm e Set.univ (cutPerm e.symm Set.univ v) i = v i
      simp [cutPerm_apply] }
  norm_map' v := by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    change ‖cutPerm e Set.univ v‖ = ‖v‖
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp
    rw [lp.norm_rpow_eq_tsum hp,lp.norm_rpow_eq_tsum hp]
    simp only [cutPerm_apply,Set.mem_univ,if_true]
    exact e.tsum_eq (fun i => ‖v i‖ ^ (2 : ENNReal).toReal)

def permConfig (g : G) : Equiv.Perm (G → I) where
  toFun x a := x (g * a)
  invFun x a := x (g⁻¹ * a)
  left_inv x := by funext; simp
  right_inv x := by funext; simp

def shiftWave (g : G) : Wave (G → I) ≃ₗᵢ[ℂ] Wave (G → I) :=
  reindexWave (permConfig g)

theorem shiftWave_apply (g : G) (v : Wave (G → I)) (x : G → I) :
    shiftWave g v x = v (fun a => x (g * a)) := by
  change cutPerm (permConfig g) Set.univ v x = _
  simp [cutPerm_apply,permConfig]

theorem shiftWave_symm (g : G) (v : Wave (G → I)) (x : G → I) :
    (shiftWave g).symm v x = v (fun a => x (g⁻¹ * a)) := by
  change cutPerm (permConfig g).symm Set.univ v x = _
  simp [cutPerm_apply,permConfig]

def waveAction (G I : Type) [Group G] :
    G →* ((Wave (G → I) →L[ℂ] Wave (G → I)) ≃⋆ₐ[ℂ] (Wave (G → I) →L[ℂ] Wave (G → I))) where
  toFun g := (shiftWave g).conjStarAlgEquiv
  map_one' := by
    apply StarAlgEquiv.ext
    intro a
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change shiftWave 1 (a ((shiftWave 1).symm v)) x = a v x
    have h : (shiftWave (1 : G)).symm v = v := by
      apply lp.ext
      funext y
      simp [shiftWave_symm]
    simp [h,shiftWave_apply]
  map_mul' g h := by
    apply StarAlgEquiv.ext
    intro a
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change shiftWave (g*h) (a ((shiftWave (g*h)).symm v)) x =
      shiftWave g (shiftWave h (a ((shiftWave h).symm ((shiftWave g).symm v)))) x
    have he : (shiftWave (g*h)).symm v = (shiftWave h).symm ((shiftWave g).symm v) := by
      apply lp.ext
      funext y
      simp [shiftWave_symm,mul_assoc]
    simp [he,shiftWave_apply,mul_assoc]
variable [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]

theorem wave_covariant (g h : G) (a : Matrix I I ℂ) :
    waveAction G I g (waveSite h a) = waveSite (g*h) a := by
  induction a using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | h_std_basis i j z =>
    have he (k : G) : waveSite k (Matrix.single i j z) = z • waveUnit k i j := by
      rw [← wave_single,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he,he,map_smul]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext x
    change shiftWave g (waveUnit h i j ((shiftWave g).symm v)) x = _
    rw [shiftWave_apply,waveUnit_apply,waveUnit_apply,shiftWave_symm]
    have hu : (fun a => Function.update (fun b => x (g*b)) h j (g⁻¹*a)) =
        Function.update x (g*h) j := by
      funext a
      by_cases ha : a = g*h
      · subst a; rw [inv_mul_cancel_left,Function.update_self,Function.update_self]
      · simp [Function.update_of_ne ha,Function.update_of_ne (show g⁻¹*a ≠ h from
          fun e => ha (by rw [← e,mul_inv_cancel_left]))]
    rw [hu]

end
end Entropy
