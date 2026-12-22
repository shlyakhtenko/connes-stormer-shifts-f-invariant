import Entropy.Tree.DefectSupport
import Entropy.Matrix.WeakCluster

namespace Entropy
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure (Set G)) (ξ : H)

omit [CompleteSpace H] in
theorem finite_excitation_bound (V : Set G) (D : Finset G → Finset G → H →L[ℂ] H)
    (hD : ∀ K F v, ‖D K F v‖ ≤ ‖v‖)
    (he : ∀ K F, μ (defectHit V K F) = ENNReal.ofReal (‖D K F ξ‖ ^ 2))
    (hd : Dense {v : H | ∃ K, ∀ F, D K F v = 0}) :
    (⨅ K : Finset G, ⨆ F : Finset G, μ (defectHit V K F)) = 0 := by
  apply nonpos_iff_eq_zero.mp
  have hc : Continuous (fun v : H => ENNReal.ofReal (‖ξ - v‖ ^ 2)) := ENNReal.continuous_ofReal.comp (show Continuous (fun v : H => ‖ξ - v‖ ^ 2) by fun_prop)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd ξ)
  apply ge_of_tendsto (show Tendsto (fun v : H => ENNReal.ofReal (‖ξ - v‖ ^ 2))
    (nhdsWithin ξ {v : H | ∃ K, ∀ F, D K F v = 0}) (nhds 0) from by
      simpa using (hc.continuousWithinAt (x := ξ) (s := {v : H | ∃ K, ∀ F, D K F v = 0})).tendsto)
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨K,hK⟩ := hv
  apply iInf_le_of_le K
  apply iSup_le
  intro F
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have h := hD K F (ξ-v)
  rw [map_sub,hK,sub_zero] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem decreasing_projection_bound (K : Finset G)
    (P : Finset G → H →L[ℂ] H) (p : H →L[ℂ] H)
    (hb : ∀ F v, ‖P F v‖ ≤ ‖v‖)
    (ha : ∀ F v w, ⟪P F v,w⟫_ℂ = ⟪v,P F w⟫_ℂ)
    (hd : ∀ F E : Finset G, F ⊆ E → ∀ v, P F (P E v) = P E v)
    (hp : ∀ v w, ⟪p v,w⟫_ℂ = ⟪v,p w⟫_ℂ)
    (hm : ∀ z, (∀ F, P F z = z) → p z = z)
    (he : ∀ F, μ (defectHit Set.univ K F)ᶜ = ENNReal.ofReal (‖P F ξ‖ ^ 2)) :
    (⨅ F : Finset G, μ (defectHit Set.univ K F)ᶜ) ≤ ENNReal.ofReal (‖p ξ‖ ^ 2) := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset G))
  obtain ⟨z,_,hz⟩ := bounded_weak_limit U (fun F => P F ξ) (norm_nonneg ξ) (fun F => hb F ξ)
  have hf (F : Finset G) : P F z = z := by
    apply ext_inner_right ℂ
    intro y
    rw [ha]
    apply tendsto_nhds_unique (hz (P F y))
    apply (hz y).congr'
    apply Ultrafilter.of_le (atTop : Filter (Finset G))
    filter_upwards [eventually_ge_atTop F] with E hE
    rw [← ha,hd F E hE]
  have ez : ⟪z,z⟫_ℂ = ⟪ξ,z⟫_ℂ := by
    apply tendsto_nhds_unique (hz z)
    exact tendsto_const_nhds.congr (fun F => by rw [ha,hf])
  have ez' : ⟪z,ξ⟫_ℂ = ⟪z,z⟫_ℂ := by
    rw [← inner_conj_symm,← ez,inner_conj_symm]
  have hle : ‖z‖ ≤ ‖p ξ‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) z (p ξ)
    rw [← hp,hm z hf,ez',inner_self_eq_norm_sq_to_K] at h
    simp only [norm_pow,RCLike.norm_ofReal,abs_norm] at h
    nlinarith [norm_nonneg z,norm_nonneg (p ξ)]
  apply le_trans _ (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2))
  have ht := ENNReal.tendsto_ofReal (hz ξ).norm
  rw [ez',inner_self_eq_norm_sq_to_K] at ht
  simp only [norm_pow,RCLike.norm_ofReal,abs_norm] at ht
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro F
  apply iInf_le_of_le F
  have e : ⟪P F ξ,ξ⟫_ℂ = ⟪P F ξ,P F ξ⟫_ℂ := by rw [← ha F (P F ξ),hd F F (by rfl)]
  rw [he,e,inner_self_eq_norm_sq_to_K]
  simp only [norm_pow,RCLike.norm_ofReal,abs_norm,le_refl]

end
end Entropy
