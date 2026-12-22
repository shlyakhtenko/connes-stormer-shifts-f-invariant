import Entropy.Matrix.ModuleLabelRight
import Entropy.Matrix.ArakiValue
import Entropy.Matrix.IntertwineCompact
namespace Entropy
open VonNeumannAlgebra WithLp ClosedSubmodule
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : VonNeumannAlgebra H) (Ω : H)

theorem module_label_graph (D : H →L[ℂ] H) (v : H)
    (hv : ∀ x ∈ A, x v = D (x Ω))
    (hs : ∀ y, star D y ∈ vectorOrbit A Ω)
    (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x)) (w : H) :
    let a := modularContraction A v (vectorPositive A Ω) w
    a = D (star D (w-a)) := by
  let ψ := vectorPositive A Ω
  let G := relativeTomitaGraph A v ψ
  let a := graphResolvent G 1 w
  let b := graphSecond G 1 w
  let r := star D (w-a)
  change a = D r
  have hr (z : H) : ⟪r,z⟫_ℝ = ⟪w-a,D z⟫_ℝ := by
    unfold r
    rw [inner_real_eq_re_inner,inner_real_eq_re_inner,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hm : toLp 2 (a,b) ∈ G := graph_resolvent_mem G 1 w
  have ha : ⟪w-a,a⟫_ℝ = ‖b‖ ^ 2 := by
    simpa only [a,b,one_mul,real_inner_self_eq_norm_sq] using graph_variation G zero_lt_one w a b hm
  let C := relativeTomitaCore A v ψ
  have hn (x : vnData A) : ‖(C x).snd‖^2 = ‖x.val Ω‖^2 := by
    rw [show ‖(C x).snd‖^2 = _ from relative_core_norm A v ψ x]
    change (vecForm Ω (x.val * star x.val)).re = _
    rw [hτ x.val x.property _ (A.toStarSubalgebra.star_mem' x.property)]
    change (⟪Ω,star x.val (x.val Ω)⟫_ℂ).re = _
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  have hle : ‖r‖^2 ≤ ‖b‖^2 := by
    let S := vectorOrbit A Ω
    have h (z : S) : 2*⟪r,z.val⟫_ℝ ≤ ‖b‖^2 + ‖z.val‖^2 := by
      refine (orbitVector_dense A Ω).induction_on
        (p := fun y => 2*⟪r,y.val⟫_ℝ ≤ ‖b‖^2 + ‖y.val‖^2) z
        (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro x
      change 2*⟪r,x.val Ω⟫_ℝ ≤ ‖b‖^2 + ‖x.val Ω‖^2
      have hx : ⟪w-a,x.val v⟫_ℝ = 1*⟪b,(C x).snd⟫_ℝ :=
        graph_variation G zero_lt_one w _ _ (relative_core_mem A v ψ x)
      rw [hr,← hv _ x.property,hx,← hn x]
      have ht := sq_nonneg ‖b - (C x).snd‖
      rw [norm_sub_sq_real] at ht
      linarith
    have ht : 2*⟪r,r⟫_ℝ ≤ ‖b‖^2 + ‖r‖^2 := h ⟨r,hs _⟩
    rw [real_inner_self_eq_norm_sq] at ht
    linarith
  have bound : ‖a-D r‖^2 ≤ ‖D‖^2 * (‖b‖^2 - 2*⟪w-a,a⟫_ℝ + ‖r‖^2) := by
    have h₁ : Continuous (fun z : WithLp 2 (H × ψ.GNS) => z.fst) := WithLp.continuous_fst ..
    have h₂ : Continuous (fun z : WithLp 2 (H × ψ.GNS) => z.snd) := WithLp.continuous_snd ..
    refine closure_minimal (s := Set.range C)
      (t := {z | ‖z.fst-D r‖^2 ≤ ‖D‖^2 * (‖z.snd‖^2 - 2*⟪w-a,z.fst⟫_ℝ + ‖r‖^2)})
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) hm
    rintro _ ⟨x,rfl⟩
    change ‖x.val v-D r‖^2 ≤ ‖D‖^2 * (‖(C x).snd‖^2 - 2*⟪w-a,x.val v⟫_ℝ + ‖r‖^2)
    rw [hn,hv _ x.property,← hr,real_inner_comm,← norm_sub_sq_real,← map_sub,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) _
  rw [ha] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    have h := bound.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
    nlinarith))

def labelRatio (x : ℝ) := x / (1+x)

theorem label_ratio_mem {x : ℝ} (h : 0 ≤ x) : labelRatio x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg h (by linarith), (div_le_one (by linarith : 0 < 1+x)).mpr (by linarith)⟩

theorem label_ratio_cont {ρ : H →L[ℂ] H} (hp : 0 ≤ ρ) :
    ContinuousOn labelRatio (spectrum ℝ ρ) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id)
    (fun _ hx => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (spectrum_nonneg_of_nonneg hp hx)))

theorem label_ratio_identity {ρ : H →L[ℂ] H} (hp : 0 ≤ ρ) (x : H) :
    cfc labelRatio ρ x = ρ (x - cfc labelRatio ρ x) := by
  have h := IsSelfAdjoint.of_nonneg hp
  have he : cfc labelRatio ρ = ρ * (1 - cfc labelRatio ρ) := by
    have hf := label_ratio_cont hp
    have h₁ : ContinuousOn (fun _ : ℝ => (1:ℝ)) (spectrum ℝ ρ) := continuousOn_const
    have eq : cfc labelRatio ρ = cfc (fun t => t * (1 - labelRatio t)) ρ := by
      apply cfc_congr
      intro t ht
      have ht' := spectrum_nonneg_of_nonneg hp ht
      unfold labelRatio
      field_simp
      ring
    rw [cfc_mul (fun t : ℝ => t) (fun t => 1 - labelRatio t) ρ continuousOn_id
      (h₁.sub hf),cfc_sub _ _ ρ h₁ hf,cfc_const _ ρ h, map_one,show cfc (fun t : ℝ => t) ρ = ρ from cfc_id ℝ ρ h] at eq
    exact eq
  exact DFunLike.congr_fun he x

theorem module_label_intertwine (D : H →L[ℂ] H) (v : H)
    (hv : ∀ x ∈ A, x v = D (x Ω))
    (hs : ∀ y, star D y ∈ vectorOrbit A Ω)
    (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x)) (x : H) :
    modularContraction A v (vectorPositive A Ω) (D x) = D (cfc labelRatio (star D * D) x) := by
  let a := modularContraction A v (vectorPositive A Ω) (D x)
  let b := D (cfc labelRatio (star D * D) x)
  have ha : a = D (star D (D x-a)) := module_label_graph A Ω D v hv hs hτ _
  have hb : b = D (star D (D x-b)) := by
    unfold b
    rw [← map_sub]
    exact congrArg D (label_ratio_identity (star_mul_self_nonneg D) x)
  have he : a-b = D (star D (b-a)) := by
    calc
      a-b = D (star D (D x-a)) - D (star D (D x-b)) := congrArg₂ (· - ·) ha hb
      _ = _ := by rw [← map_sub,← map_sub,sub_sub_sub_cancel_left]
  have hh := congrArg (fun z => ⟪a-b,z⟫_ℝ) he
  dsimp only at hh
  rw [real_inner_self_eq_norm_sq,← neg_sub a b,map_neg,map_neg,inner_neg_right,
    inner_real_eq_re_inner,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,← inner_real_eq_re_inner,real_inner_self_eq_norm_sq] at hh
  change a = b
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖star D (a-b)‖]))
end
end Entropy
