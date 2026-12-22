import Entropy.Matrix.FactorCover
import Entropy.Matrix.ModuleLabelRight
import Entropy.Matrix.AmplifiedAlgebra
namespace Entropy
open ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem module_cover (M : VonNeumannAlgebra H) (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ)
    (hf : ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hn : ∀ q ∈ M, star q = q → q*q = q → 0 ≤ T q)
    (htr : ∀ a ∈ M, T (star a*a) = T (a*star a))
    {p : H →L[ℂ] H} (hp : p ∈ M) (ps : star p = p) (pp : p*p = p)
    (n : ℕ) (q : H →L[ℂ] H) (hq : q ∈ M) (qs : star q = q) (qq : q*q = q)
    (hh : T q < n*T p) :
    ∃ (m : ℕ) (a : Fin m → M.toStarSubalgebra), ∑ i, (a i).val*p*star (a i).val = q := by
  revert q
  revert n
  intro k
  induction k with
  | zero =>
    intro q hq qs qq hh
    rw [Nat.cast_zero,zero_mul] at hh
    exact False.elim ((hn q hq qs qq).not_gt hh)
  | succ k ih =>
    intro q hq qs qq hh
    obtain ⟨a,hm,ha,hr,hl,he⟩ := compare_projections M hf hp hq ps qs pp qq
    rcases he with he|he
    · have hl' := congrArg star hl
      rw [star_mul,qs] at hl'
      have ha' := congrArg star ha
      rw [star_mul,star_mul,star_star,mul_assoc] at ha'
      have hs := link_residual (a := star a) (by rw [star_star]; exact ha') hl' qs qq
      simp only [star_star] at hs
      have hw := htr a hm
      rw [he] at hw
      have hlt : T (q-a*star a) < k*T p := by
        rw [map_sub,← hw]
        rw [Nat.cast_succ,add_mul,one_mul] at hh
        linarith
      obtain ⟨m,b,hb⟩ := ih _ (M.sub_mem hq (M.mul_mem hm (M.toStarSubalgebra.star_mem' hm)))
        hs.1 hs.2.1 hlt
      refine ⟨m+1,Fin.cons (⟨a,hm⟩ : M.toStarSubalgebra) b,?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hb,hr,add_sub_cancel]
    · refine ⟨1,fun _ => ⟨a,hm⟩,?_⟩
      simp [hr,he]


theorem module_standard_cover {G : Type} [Group G] {A C : VonNeumannAlgebra H}
    {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {Ω : H} {t : ℝ} {U : G →* (H ≃ₗᵢ[ℂ] H)}
    (m : ModuleLabelTrace A.commutant C T (vectorOrbit A Ω).starProjection t U)
    (hf : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)) :
    let e := (vectorOrbit A Ω).starProjection
    ∃ (n : ℕ) (a : Fin (n+1) → H →L[ℂ] H), a 0 = e ∧
      (∀ i, a i ∈ A.commutant) ∧ (∀ i, e * a i = a i) ∧
      (∑ i, star (a i) * a i = 1) ∧ (∀ i, i ≠ 0 → a i Ω = 0) := by
  intro e
  have hes : star e = e := (isSelfAdjoint_starProjection _).star_eq
  have hee : e*e = e := by simpa only [hes] using (show star e * e = e from m.proj)
  have h₁ : T e = 1 := by simpa using m.standard 1
  have hΩ : e Ω = Ω := Submodule.starProjection_eq_self_iff.mpr (orbit_self Ω A)
  obtain ⟨k,hk⟩ := exists_nat_gt (T (1-e))
  have hf' : ∀ a ∈ A.commutant, a ∈ A.commutant.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
    rw [commutant_commutant]
    exact fun a ha hb => hf a hb ha
  obtain ⟨n,b,hb⟩ := module_cover A.commutant T hf'
    (fun q _ qs qq => (map_zero T).symm.le.trans (m.mono (by
      simpa only [qs,qq] using star_mul_self_nonneg q)))
    (fun a ha => m.trace _ (A.commutant.toStarSubalgebra.star_mem' ha) a ha)
    m.mem hes hee k (1-e) (A.commutant.sub_mem A.commutant.one_mem m.mem)
    (by rw [star_sub,star_one,hes]) (by rw [sub_mul,one_mul,mul_sub,mul_one,hee,sub_self,sub_zero])
    (by rw [h₁,mul_one]; exact hk)
  let a : Fin (n+1) → H →L[ℂ] H := Fin.cons e (fun i => e * star (b i).val)
  have ha : ∑ i, star (a i) * a i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [a,Fin.cons_zero,Fin.cons_succ,star_mul,star_star,hes,hee,← mul_assoc]
    change ∑ i, (b i).val * e * star (b i).val = 1 - e at hb
    simp only [mul_assoc (b _).val e e,hee,hb,add_sub_cancel]
  refine ⟨n,a,rfl,?_,?_,ha,?_⟩
  · intro i
    refine Fin.cases m.mem (fun k => ?_) i
    exact A.commutant.mul_mem m.mem (A.commutant.toStarSubalgebra.star_mem' (b k).property)
  · intro i
    refine Fin.cases hee (fun k => ?_) i
    simp only [a,Fin.cons_succ,← mul_assoc,hee]
  have hsum : ∑ i, ‖a i Ω‖^2 = ‖Ω‖^2 := by
    have h := congrArg (fun y : H →L[ℂ] H => (vecForm Ω y).re) ha
    simp only [map_sum,Complex.re_sum] at h
    convert h using 1
    · apply Finset.sum_congr rfl
      intro i _
      change _ = (⟪Ω,star (a i) (a i Ω)⟫_ℂ).re
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) _
    exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [Fin.sum_univ_succ,show a 0 = e from rfl,hΩ,add_eq_left] at hsum
  intro i
  refine Fin.cases (by simp) (fun k _ => ?_) i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖a (Fin.succ j) Ω‖)).mp hsum k
    (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem module_standard_embedding {G : Type} [Group G] {A C : VonNeumannAlgebra H}
    {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {Ω : H} {t : ℝ} {U : G →* (H ≃ₗᵢ[ℂ] H)}
    (m : ModuleLabelTrace A.commutant C T (vectorOrbit A Ω).starProjection t U)
    (hf : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)) :
    ∃ n : ℕ, ∃ V : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin (n+1) => vectorOrbit A Ω),
      (∀ x ∈ A, ∀ z i, (V (x z) i).val = x (V z i).val) ∧
      (∀ z : vectorOrbit A Ω, V z.val = oneSlot 0 z) := by
  obtain ⟨n,a,h₀,hm,he,hs,_⟩ := module_standard_cover m hf
  let S := vectorOrbit A Ω
  have hin (i) (z : H) : a i z ∈ S :=
    Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun (he i) z)
  let F : H →ₗ[ℂ] PiLp 2 (fun _ : Fin (n+1) => S) :=
    { toFun := fun z => WithLp.toLp 2 (fun i => ⟨a i z,hin i z⟩)
      map_add' := by
        intro x y
        ext i
        exact map_add (a i) x y
      map_smul' := by
        intro c x
        ext i
        exact map_smul (a i) c x }
  have hinner (z : H) : ⟪F z,F z⟫_ℂ = ⟪z,z⟫_ℂ := by
    rw [PiLp.inner_apply]
    calc
      _ = ∑ i, ⟪z,(star (a i) * a i) z⟫_ℂ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
        rfl
      _ = _ := by rw [← inner_sum,← ContinuousLinearMap.sum_apply,hs,ContinuousLinearMap.one_apply]
  have hiso (z : H) : ‖F z‖ = ‖z‖ := by
    have hh : ‖F z‖^2 = ‖z‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),hinner,norm_sq_eq_re_inner (𝕜 := ℂ)]
    nlinarith [norm_nonneg (F z),norm_nonneg z]
  let V : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin (n+1) => S) := ⟨F,hiso⟩
  refine ⟨n,V,?_,?_⟩
  · intro x hx z i
    exact (DFunLike.congr_fun (mem_commutant_iff.mp (hm i) x hx) z).symm
  intro z
  have hzero : V z.val 0 = z := by
    apply Subtype.ext
    change a 0 z.val = z.val
    rw [h₀]
    exact Submodule.starProjection_eq_self_iff.mpr z.property
  have hn : ‖oneSlot (0 : Fin (n+1)) z‖^2 = ‖z‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),finite_slot_pair,slot_apply,if_pos rfl,
      norm_sq_eq_re_inner (𝕜 := ℂ)]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,hn,V.norm_map,inner_real_eq_re_inner,finite_slot_pair,hzero]
  change ‖z‖^2 - 2*(⟪z,z⟫_ℂ).re + ‖z‖^2 = 0
  have h : (⟪z,z⟫_ℂ).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  rw [h]
  ring
end
end Entropy
