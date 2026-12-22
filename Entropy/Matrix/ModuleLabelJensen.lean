import Entropy.Matrix.ModuleLabelTangents
import Entropy.Matrix.ModuleLabelDensity
namespace Entropy
open VonNeumannAlgebra Filter Set Topology Real Finset
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] {N C : VonNeumannAlgebra H}
  {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {e : H →L[ℂ] H} {t : ℝ}
  {U : G →* (H ≃ₗᵢ[ℂ] H)} (m : ModuleLabelTrace N C T e t U)

theorem module_cfc_mem (B : VonNeumannAlgebra H) {b : H →L[ℂ] H} (h : b ∈ B)
    (hb : IsSelfAdjoint b) (f : C(spectrum ℝ b,ℝ)) : cfcHom hb f ∈ B := by
  rw [← commutant_commutant B,mem_commutant_iff]
  intro y hy
  have hc : Commute b y := mem_commutant_iff.mp hy _ h
  exact (Commute.cfcHom hb hc (hb.star_eq.symm ▸ hc) f).symm.eq

include m in
theorem module_trace_test {a b x : H →L[ℂ] H} (ha : a ∈ N) (hb : b ∈ N)
    (hx : x ∈ N) (h : a ≤ b) :
    T (a * (x * star x)) ≤ T (b * (x * star x)) := by
  apply sub_nonneg.mp
  rw [← map_sub,← sub_mul,← mul_assoc,m.trace _ (N.mul_mem (N.sub_mem hb ha) hx)
    _ (N.toStarSubalgebra.star_mem' hx),← mul_assoc]
  exact (map_zero T).symm.le.trans (m.mono (star_left_conjugate_nonneg (sub_nonneg.mpr h) _))

include m in
theorem module_trace_jensen {a b : H →L[ℂ] H} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hna : a ∈ N) (hnb : b ∈ N)
    (ht : ∀ f : C(spectrum ℝ b,ℝ), T (a * cfcHom hb.isSelfAdjoint f) =
      T (b * cfcHom hb.isSelfAdjoint f)) :
    T (cfc negMulLog a) ≤ T (cfc negMulLog b) := by
  let s := spectrum ℝ b
  let φ := cfcHom (R := ℝ) hb.isSelfAdjoint
  let z : C(s,ℝ) := (ContinuousMap.id ℝ).restrict s
  let η : C(s,ℝ) := ⟨_,continuous_negMulLog.continuousOn.restrict⟩
  have hz : φ z = b := cfcHom_id hb.isSelfAdjoint
  have hη : φ η = cfc negMulLog b := (cfc_apply negMulLog b hb.isSelfAdjoint
    continuous_negMulLog.continuousOn).symm
  have Hε (ε : ℝ) (he : 0 < ε) :
      T (cfc negMulLog a) ≤ T (cfc negMulLog b) + ε*t := by
    obtain ⟨F,r,p,hr,hp,hu,hw⟩ := module_tangent_partition s
      (fun _ hx => spectrum_nonneg_of_nonneg hb hx) ε he
    have hi (i : s) : T (cfc negMulLog a * φ (p i)) ≤
        T ((cfc negMulLog b + ε • (1 : H →L[ℂ] H)) * φ (p i)) := by
      let y : C(s,ℝ) := ⟨fun x => Real.sqrt (p i x),by fun_prop⟩
      have hy : φ (p i) = φ y * star (φ y) := by
        rw [← map_star,← map_mul]
        apply congrArg φ
        ext x
        change p i x = Real.sqrt (p i x) * star (Real.sqrt (p i x))
        rw [star_trivial]; exact (Real.mul_self_sqrt (hp i x)).symm
      let d := log (r i) - 1
      let c := (r i)⁻¹
      have hl : cfc negMulLog a ≤ c • (1 : H →L[ℂ] H) + d • a := by
        have h : cfc negMulLog a ≤ cfc (fun x => c + d*x) a :=
          cfc_mono (fun x hx => (module_label_bounds (hr i)
            (spectrum_nonneg_of_nonneg ha hx)).2) continuous_negMulLog.continuousOn (by fun_prop)
        rwa [cfc_add a (fun _ : ℝ => c) (fun x => d*x),cfc_const c a ha.isSelfAdjoint,
          Algebra.algebraMap_eq_smul_one,cfc_const_mul_id d a ha.isSelfAdjoint] at h
      have hm : c • (1 : H →L[ℂ] H) + d • a ∈ N := by
        rw [← Complex.coe_smul,← Complex.coe_smul]
        exact N.add_mem (N.toStarSubalgebra.smul_mem N.one_mem _)
          (N.toStarSubalgebra.smul_mem hna _)
      have hl' := module_trace_test m (module_eta_mem N ha.isSelfAdjoint hna) hm
        (module_cfc_mem N hnb hb.isSelfAdjoint y) hl
      rw [← hy] at hl'
      refine hl'.trans ?_
      have hk : (c • (1 : C(s,ℝ)) + d • z) * p i ≤ (η + ε • (1 : C(s,ℝ))) * p i := by
        intro x
        simpa [labelTangent,c,d,z,η] using hw i x
      have hv := (cfcHom_le_iff hb.isSelfAdjoint).mpr hk
      change φ _ ≤ φ _ at hv
      rw [map_mul,map_mul,map_add,map_add,map_smul,map_smul,map_smul,map_one,hz,hη] at hv
      refine le_trans ?_ (m.mono hv)
      rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_add,map_add,
        map_smul,map_smul,ht,map_smul]
    have hsum := Finset.sum_le_sum (s := F) (fun i _ => hi i)
    rw [← map_sum,← map_sum,← Finset.mul_sum,← Finset.mul_sum,← map_sum,hu,map_one,
      mul_one,mul_one,map_add,map_smul,smul_eq_mul] at hsum
    have h1 : T 1 = t := by simpa using m.unit 1
    rwa [h1] at hsum
  by_contra! h
  have he := Hε ((T (cfc negMulLog a) - T (cfc negMulLog b))/t/2)
    (half_pos (div_pos (sub_pos.mpr h) m.pos))
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ m.pos.ne'] at he
  linarith
end
end Entropy
