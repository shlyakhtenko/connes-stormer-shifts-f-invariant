import Entropy.Matrix.LinkLimit
import Mathlib.Order.Zorn

namespace Entropy
open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H}

def linkExtends (a b : H →L[ℂ] H) : Prop :=
  ∀ u v : H →L[ℂ] H, a*u = v → star a*v = u → b*u = v ∧ star b*v = u

theorem link_norm (a : H →L[ℂ] H) (ha : a*(star a*a) = a) : ‖a‖ ≤ 1 := by
  have h : (star a*a)*(star a*a) = star a*a := by rw [mul_assoc,ha]
  have hh : ‖star (star a*a)*(star a*a)‖ = ‖star a*a‖*‖star a*a‖ := CStarRing.norm_star_mul_self
  rw [star_mul,star_star,h,CStarRing.norm_star_mul_self] at hh
  by_contra! he
  have hgt : 1 < ‖a‖*‖a‖ := one_lt_mul_of_lt_of_le he he.le
  exact (ne_of_lt (show ‖a‖*‖a‖ < ‖a‖*‖a‖*(‖a‖*‖a‖) by simpa using mul_lt_mul_of_pos_left hgt (zero_lt_one.trans hgt))) hh

structure PartialLink (p q : H →L[ℂ] H) where
  val : H →L[ℂ] H
  property : val ∈ M ∧ val*(star val*val) = val ∧ val*p = val ∧ q*val = val

theorem maximal_link (p q : H →L[ℂ] H) :
    ∃ a ∈ M, a*(star a*a) = a ∧ a*p = a ∧ q*a = a ∧
      ∀ b ∈ M, b*(star b*b) = b → b*p = b → q*b = b →
        linkExtends a b → linkExtends b a := by
  let D := PartialLink M p q
  letI : Nonempty D := ⟨⟨0,by simp⟩⟩
  letI : Preorder D := {
    le := fun a b => linkExtends a.val b.val
    le_refl := fun a u v hu hv => ⟨hu,hv⟩
    le_trans := fun a b c hab hbc u v hu hv =>
      hbc u v (hab u v hu hv).1 (hab u v hu hv).2 }
  suffices h : ∃ a : D, ∀ b : D, a ≤ b → b ≤ a by
    obtain ⟨a,ha⟩ := h
    exact ⟨_,a.property.1,a.property.2.1,a.property.2.2.1,a.property.2.2.2,
      fun b hb h₁ h₂ h₃ => ha ⟨b,hb,h₁,h₂,h₃⟩⟩
  refine exists_maximal_of_nonempty_chains_bounded (r := fun a b : D => a ≤ b) ?_ (fun hab hbc => le_trans hab hbc)
  intro c hc hn
  letI : Nonempty c := hn.to_subtype
  letI : IsDirectedOrder c := ⟨fun a b => by
    rcases hc.total a.property b.property with h|h
    · exact ⟨b,h,le_rfl⟩
    · exact ⟨a,le_rfl,h⟩⟩
  let F := Ultrafilter.of (atTop : Filter c)
  let X := fun i : c => i.val.val
  obtain ⟨x,hx⟩ := operator_cluster F X (zero_le_one : (0:ℝ) ≤ 1) (fun i u =>
    ((X i).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (link_norm _ i.val.property.2.1) (norm_nonneg _)))
  have he (a : D) (ha : a ∈ c) : linkExtends a.val x := by
    intro u v hu hv
    have ht : ∀ᶠ i in (F : Filter c), X i*u = v ∧ star (X i)*v = u := by
      apply Ultrafilter.of_le (atTop : Filter c)
      filter_upwards [eventually_ge_atTop (⟨a,ha⟩ : c)] with i hi
      exact (show linkExtends a.val (X i) from hi) u v hu hv
    exact ⟨weak_right_fixed hx _ _ (ht.mono fun _ h => h.1),
      weak_right_fixed (weak_adjoint_link hx) _ _ (ht.mono fun _ h => h.2)⟩
  have hr : x*p = x := by
    simpa only [one_mul,mul_one] using weak_sandwich_eq hx 1 p 1 1
      (Eventually.of_forall fun i => by simp only [one_mul,mul_one]; exact i.val.property.2.2.1)
  have hl : q*x = x := by
    simpa only [one_mul,mul_one] using weak_sandwich_eq hx q 1 1 1
      (Eventually.of_forall fun i => by simp only [one_mul,mul_one]; exact i.val.property.2.2.2)
  have hpi : x*(star x*x) = x := by
    rw [← mul_assoc]
    suffices h : ∀ i, (x*star x)*X i = X i by
      simpa only [one_mul,mul_one] using weak_sandwich_eq hx (x*star x) 1 1 1
        (Eventually.of_forall fun i => by simp only [one_mul,mul_one,h i])
    intro i
    obtain ⟨h₁,h₂⟩ := he i.val i.property _ _ i.val.property.2.1 rfl
    change x*star x*i.val.val = i.val.val
    rw [mul_assoc,h₂,h₁]
  exact ⟨⟨x,weak_vn_mem M hx (fun i => i.val.property.1),hpi,hr,hl⟩,he⟩

end
end Entropy
