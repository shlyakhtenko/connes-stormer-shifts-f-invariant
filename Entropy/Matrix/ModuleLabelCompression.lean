import Entropy.Matrix.ModuleLabelMoment
import Entropy.Matrix.ModuleLabelPolar
namespace Entropy
open VonNeumannAlgebra Filter Set Topology Real
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] {N C : VonNeumannAlgebra H}
  {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {e : H →L[ℂ] H} {t : ℝ}
  {U : G →* (H ≃ₗᵢ[ℂ] H)} (m : ModuleLabelTrace N C T e t U)
  {K : Type} [Fintype K] [DecidableEq K] (P : LabelPartition K (operatorData H))

def compressedLabels (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ) (e : H →L[ℂ] H)
    (Q : LabelPartition K (operatorData H)) :=
  ∑ i, T (cfc negMulLog (e * projectionAtom Q i * e))

include m in
theorem module_label_compression (hp : partitionAlgebra P ≤ N) :
    compressedLabels T e P = T (cfc negMulLog (operatorPinch P e)) := by
  have hes : star e = e := by
    have h := (congrArg star m.proj).symm
    rw [star_mul,star_star,m.proj] at h
    exact h
  have hee : e*e = e := by simpa only [hes] using m.proj
  let a := operatorPinch P e
  have ha : IsSelfAdjoint a := by
    change star (∑ i, projectionAtom P i * e * projectionAtom P i) = _
    simp only [star_sum,star_mul,projection_adjoint,hes, a,operatorPinch,mul_assoc]
  have h (i : K) : T (cfc negMulLog (e * projectionAtom P i * e)) =
      T (cfc negMulLog a * projectionAtom P i) := by
    let q := projectionAtom P i
    have hq : star q = q := projection_adjoint P i
    have hqq : q*q = q := (projection_ortho P i i).trans (if_pos rfl)
    have h₁ : star (q*e)*(q*e) = e*q*e := by
      rw [star_mul,hq,hes,← mul_assoc,mul_assoc e,hqq]
    have h₂ : q*e*star (q*e) = q*e*q := by
      rw [star_mul,hq,hes,← mul_assoc,mul_assoc q,hee]
    have h₃ : IsSelfAdjoint (q*e*q) := by
      rw [← h₂]; exact IsSelfAdjoint.of_nonneg (mul_star_self_nonneg _)
    have h₄ : a*q = q*e*q := (pinch_commutes P e i).symm.trans (pinch_left P e i)
    have h₅ : q*(q*e*q) = q*e*q := by rw [← mul_assoc,← mul_assoc,hqq]
    have hw := module_eta_intertwine h₃ ha (h₄.trans h₅.symm)
    rw [module_eta_support h₃ h₅] at hw
    have ht := module_eta_polar N T m.trace (q*e) (N.mul_mem (hp (partition_mem P i)) m.mem)
    rw [h₁,h₂] at ht
    exact ht.trans (congrArg T hw.symm)
  unfold compressedLabels
  simp_rw [h]
  rw [← map_sum,← Finset.mul_sum,projection_total,mul_one]

include m in
theorem compressed_labels_limit {J : Type} [Preorder J]
    {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (Q : ∀ j, LabelPartition (I j) (operatorData H))
    (hm : Monotone (fun j => partitionAlgebra (Q j)))
    (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C) :
    Tendsto (fun j => compressedLabels T e (Q j)) atTop (𝓝 (log t)) := by
  apply (module_label_entropy m Q hm hs).congr
  intro j
  apply (module_label_compression m (Q j) _).symm
  exact le_trans (le_sSup (mem_range_self j)) (hs.symm ▸ m.sub)
end
end Entropy
