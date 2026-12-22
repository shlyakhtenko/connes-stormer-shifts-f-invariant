import Entropy.Matrix.EigenProduct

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

structure HomogeneousLift (t : ℝ) where
  T : homogeneousSpace M ξ t ≃ₗ[ℂ] homogeneousSpace N η t
  inner : ∀ a b : homogeneousSpace M ξ t,
    centralGraph _ _ θ (star a.val*b.val) (star (T a).val*(T b).val) ∧
    centralGraph _ _ θ (a.val*star b.val) ((T a).val*star (T b).val)
  bimodule : ∀ a b : (stateCentralizer M ξ).toStarSubalgebra,
    ∀ x y : homogeneousSpace M ξ t, y.val = a.val*x.val*b.val →
      (T y).val = (θ a).val*(T x).val*(θ b).val

theorem lift_exists
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (ht : t ≠ 0) (h : matchedCorner M ξ N η θ t) :
    Nonempty (HomogeneousLift M ξ N η θ t) := by
  obtain ⟨T,hi,hb⟩ := factor_lift M ξ N η θ hf hsep ht h
  exact ⟨⟨T,hi,hb⟩⟩

variable {M ξ N η θ} {s : ℝ}

theorem HomogeneousLift.middle (L : HomogeneousLift M ξ N η θ t)
    (u v : homogeneousSpace M ξ t) (a : (stateCentralizer M ξ).toStarSubalgebra) :
    centralGraph _ _ θ (star u.val*a.val*v.val)
      (star (L.T u).val*(θ a).val*(L.T v).val) := by
  let w : homogeneousSpace M ξ t := ⟨a.val*v.val*1,
    eigen_corner M ξ (t := t) (x := v.val) v.property a.property (stateCentralizer M ξ).one_mem⟩
  have h := (L.inner u w).1
  rw [L.bimodule a 1 v w rfl,map_one] at h
  change centralGraph _ _ θ (star u.val*(a.val*v.val*1))
    (star (L.T u).val*((θ a).val*(L.T v).val*1)) at h
  simpa only [mul_one,mul_assoc] using h

theorem HomogeneousLift.frame (L : HomogeneousLift M ξ N η θ t)
    {I : Type} [Fintype I] (u : I → homogeneousSpace M ξ t)
    (hu : ∑ i, (u i).val*star (u i).val = 1) :
    ∑ i, (L.T (u i)).val*star (L.T (u i)).val = 1 := by
  have h := centralGraph.sum Finset.univ _ _ (fun i _ => (L.inner (u i) (u i)).2)
  rw [hu] at h
  exact graph_unique _ _ θ h ⟨1,rfl,by rw [map_one];rfl⟩

theorem frame_product {I J : Type} [Fintype I] [Fintype J]
    (u : I → H →L[ℂ] H) (v : J → H →L[ℂ] H)
    (hu : ∑ i, u i*star (u i) = 1) (hv : ∑ j, v j*star (v j) = 1) :
    ∑ p : I × J, u p.1*v p.2*star (u p.1*v p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  convert hu using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_mul,mul_assoc,← Finset.mul_sum]
  simp only [← mul_assoc,← Finset.sum_mul,hv,one_mul]

def eigenPair (u : homogeneousSpace M ξ t) (v : homogeneousSpace M ξ s) :
    homogeneousSpace M ξ (t*s) :=
  ⟨u.val*v.val,eigen_multiply M ξ (t := t) (s := s) (x := u.val) (y := v.val)
    u.property v.property⟩

end
end Entropy
