import Entropy.Matrix.RelativeLogColumn

namespace Entropy
open WithLp ClosedSubmodule
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem absolute_polar_apply (S : StandardSubspace H) (x : H) :
    tomitaAbsolute S (polarJ S x) = tomitaDifference S x := by
  have hc := anti_continuous _ (polar_anti S)
  refine (difference_dense S).induction_on (p := fun y =>
    tomitaAbsolute S (polarJ S y) = tomitaDifference S y) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [polar_difference, absolute_square]

theorem graph_absolute_range (S : StandardSubspace (WithLp 2 (H × K)))
    (hg : conjugateGraph S.toClosedSubmodule) (v : H) (w e : K)
    (hm : toLp 2 (v,w) ∈ S.toClosedSubmodule)
    (he : ∀ x y, toLp 2 (x,y) ∈ S.toClosedSubmodule → ⟪v,x⟫_ℝ = ⟪e,y⟫_ℝ) :
    ∃ z, tomitaAbsolute S z = firstColumn v := by
  let G := S.toClosedSubmodule
  let a := toLp 2 ((0:H),w+e)
  have hp : realProj G a = toLp 2 (v,w) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm fun u hu => ?_
    change ⟪(0:H)-v,u.fst⟫_ℝ + ⟪w+e-w,u.snd⟫_ℝ = 0
    rw [zero_sub, inner_neg_left, add_sub_cancel_left, he u.fst u.snd hu, neg_add_cancel]
  have hn : toLp 2 (-v,w) ∈ G.mulI := by
    simpa only [← toLp_neg, Prod.neg_mk, neg_neg] using (G.mulI).neg_mem (graph_reflect_mem G hg hm)
  have hq : realProj G.mulI a = toLp 2 (-v,w) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hn fun u hu => ?_
    change ⟪(0:H)- -v,u.fst⟫_ℝ + ⟪w+e-w,u.snd⟫_ℝ = 0
    rw [zero_sub, neg_neg, add_sub_cancel_left, he u.fst (-u.snd) (graph_reflect_back G hg hu),
      inner_neg_right, neg_add_cancel]
  have hd : tomitaDifference S a = firstColumn v + firstColumn v := by
    change realProj G a - realProj G.mulI a = toLp 2 (v,0) + toLp 2 (v,0)
    rw [hp,hq, ← toLp_sub, ← toLp_add, Prod.mk_sub_mk, Prod.mk_add_mk, sub_neg_eq_add,
      sub_self, add_zero]
  exact ⟨(2:ℝ)⁻¹ • polarJ S a, by
    rw [← Complex.coe_smul, map_smul, absolute_polar_apply, hd, Complex.coe_smul,
      ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]⟩
end
end Entropy
