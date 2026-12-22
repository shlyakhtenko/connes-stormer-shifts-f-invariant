import Entropy.Matrix.MatchedCocycle

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

variable {G : Type} [Group G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))
  (hm : liftMultiplication d L (fun _ _ => 1))

def centralAt (a : (stateCentralizer M ξ).toStarSubalgebra) :
    homogeneousSpace M ξ (d 1) := by
  refine ⟨a.val,?_⟩
  rw [map_one]
  obtain ⟨ha,h⟩ := (stateCentralizer_iff M ξ _).mp a.property
  refine ⟨ha,fun b hb => ?_⟩
  rw [Complex.ofReal_one,one_mul]
  exact h b hb

include hm in
theorem lift_at_one (a : (stateCentralizer M ξ).toStarSubalgebra) :
    ((L 1).T (centralAt d a)).val = (θ a).val := by
  let u : homogeneousSpace M ξ (d 1) := centralAt d (1 : (stateCentralizer M ξ).toStarSubalgebra)
  let y : homogeneousSpace N η (d 1) := centralAt d (1 : (stateCentralizer N η).toStarSubalgebra)
  obtain ⟨v,hv⟩ := (L 1).T.surjective y
  have e := hm 1 1 u v (pairAt d 1 1 u v) rfl
  have he := lift_reindex d L (one_mul (1 : G)) (pairAt d 1 1 u v) v (one_mul v.val)
  rw [he,one_smul,hv,show y.val = 1 from rfl,mul_one] at e
  have h := (L 1).bimodule a 1 u (centralAt d a) (by
    change a.val = a.val*1*1
    rw [mul_one,mul_one])
  rw [e,map_one θ,mul_one] at h
  exact h.trans (mul_one _)

def adjointAt (g : G) (u : homogeneousSpace M ξ (d g)) : homogeneousSpace M ξ (d g⁻¹) := by
  refine ⟨star u.val,?_⟩
  have h : stateEigen M ξ (d g*d g⁻¹) 1 := by
    rw [← map_mul,mul_inv_cancel]
    exact (centralAt d (1 : (stateCentralizer M ξ).toStarSubalgebra)).property
  have e := eigen_cancel M ξ (x := u.val) ((Group.isUnit g).map d).ne_zero u.property h
  rw [mul_one] at e
  exact e

include hm in
theorem lift_star (g : G) (hf : eigenFrame M ξ (d g)) (u : homogeneousSpace M ξ (d g)) :
    ((L g⁻¹).T (adjointAt d g u)).val = star ((L g).T u).val := by
  let z := adjointAt d g u
  have hh (v : homogeneousSpace M ξ (d g)) :
      ((L g⁻¹).T z).val*((L g).T v).val = star ((L g).T u).val*((L g).T v).val := by
    obtain ⟨a,ha,hb⟩ := ((L g).inner u v).1
    have h := hm g⁻¹ g z v (pairAt d g⁻¹ g z v) rfl
    have he := lift_reindex d L (inv_mul_cancel g) (pairAt d g⁻¹ g z v) (centralAt d a) ha
    rw [one_smul,he,lift_at_one d L hm,← hb] at h
    exact h
  obtain ⟨n,x,hx,he⟩ := hf
  let X : Fin n → homogeneousSpace M ξ (d g) := fun i => ⟨x i,hx i⟩
  have h := (L g).frame X he
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => congrArg (fun b => b*star ((L g).T (X i)).val) (hh (X i)))
  simp only [mul_assoc,← Finset.mul_sum,h,mul_one] at e
  exact e

end
end Entropy
