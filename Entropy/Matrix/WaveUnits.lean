import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Entropy
noncomputable section
open scoped InnerProductSpace
variable {Ω : Type}
abbrev Wave (Ω : Type) := lp (fun _ : Ω => ℂ) 2

def cutPerm (e : Equiv.Perm Ω) (s : Set Ω) : Wave Ω →L[ℂ] Wave Ω := by
  classical
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hsum (x : Wave Ω) : Summable (fun i => ‖x (e i)‖ ^ (2 : ENNReal).toReal) :=
    e.summable_iff.mpr ((lp.memℓp x).summable hp)
  let L : Wave Ω →ₗ[ℂ] Wave Ω := {
    toFun x := ⟨fun i => if i ∈ s then x (e i) else 0, by
      apply (memℓp_gen_iff hp).mpr
      refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ (hsum x)
      intro i
      by_cases hi : i ∈ s <;> simp [hi]⟩
    map_add' x y := by
      apply lp.ext
      funext i
      change (if i ∈ s then x (e i) + y (e i) else 0) =
        (if i ∈ s then x (e i) else 0) + (if i ∈ s then y (e i) else 0)
      split <;> simp
    map_smul' z x := by
      apply lp.ext
      funext i
      change (if i ∈ s then z • x (e i) else 0) = z • (if i ∈ s then x (e i) else 0)
      split <;> simp }
  refine L.mkContinuous 1 fun x => ?_
  rw [one_mul]
  apply lp.norm_le_of_tsum_le hp (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum hp,← e.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)]
  apply Summable.tsum_le_tsum _ ((lp.memℓp (L x)).summable hp) (hsum x)
  intro i
  change ‖if i ∈ s then x (e i) else 0‖ ^ _ ≤ _
  by_cases hi : i ∈ s <;> simp [hi]

open scoped Classical in
theorem cutPerm_apply (e : Equiv.Perm Ω) (s : Set Ω) (x : Wave Ω) (i : Ω) :
    cutPerm e s x i = if i ∈ s then x (e i) else 0 := rfl

theorem cutPerm_star (e : Equiv.Perm Ω) (s t : Set Ω)
    (h : ∀ i, i ∈ s ↔ e i ∈ t) : star (cutPerm e s) = cutPerm e.symm t := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪(cutPerm e s).adjoint x,y⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine (tsum_congr ?_).trans (e.tsum_eq (fun i => ⟪cutPerm e.symm t x i,y i⟫_ℂ))
  intro i
  simp only [cutPerm_apply,Equiv.symm_apply_apply,← h]
  split <;> simp
variable {G I : Type} [DecidableEq G] [DecidableEq I]

def flipSite (g : G) (i j : I) : Equiv.Perm (G → I) where
  toFun x := Function.update x g (Equiv.swap i j (x g))
  invFun x := Function.update x g (Equiv.swap i j (x g))
  left_inv x := by simp
  right_inv x := by simp

def waveUnit (g : G) (i j : I) : Wave (G → I) →L[ℂ] Wave (G → I) :=
  cutPerm (flipSite g i j) {x | x g = i}

theorem waveUnit_apply (g : G) (i j : I) (v : Wave (G → I)) (x : G → I) :
    waveUnit g i j v x = if x g = i then v (Function.update x g j) else 0 := by
  rw [waveUnit,cutPerm_apply]
  by_cases h : x g = i <;> simp [h,flipSite]

theorem waveUnit_star (g : G) (i j : I) :
    star (waveUnit g i j) = waveUnit g j i := by
  have he : (flipSite g i j).symm = flipSite g j i := by
    ext x k
    simp [flipSite,Equiv.swap_comm i j]
  unfold waveUnit
  rw [← he]
  apply cutPerm_star
  intro x
  simp only [Set.mem_setOf_eq,flipSite,Equiv.coe_fn_mk,Function.update_self]
  have e := (Equiv.swap i j).injective.eq_iff (a := x g) (b := i)
  rwa [Equiv.swap_apply_left,iff_comm] at e

theorem waveUnit_mul (g : G) (i j k l : I) :
    waveUnit g i j * waveUnit g k l = if j = k then waveUnit g i l else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext x
  by_cases h : j = k <;> simp [ContinuousLinearMap.mul_apply,waveUnit_apply,h]
  rfl

theorem waveUnit_commute (g h : G) (hne : g ≠ h) (i j k l : I) :
    Commute (waveUnit g i j) (waveUnit h k l) := by
  unfold Commute SemiconjBy
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext x
  simp only [ContinuousLinearMap.mul_apply,waveUnit_apply,
    Function.update_of_ne hne,Function.update_of_ne hne.symm]
  split_ifs <;> simp [Function.update_comm hne]

theorem waveUnit_total [Fintype I] (g : G) :
    ∑ i : I, waveUnit g i i = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext x
  rw [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
  simp [waveUnit_apply]

end
end Entropy
