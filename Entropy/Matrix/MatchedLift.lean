import Entropy.Matrix.HomogeneousEquiv
import Entropy.Matrix.MatchedSandwich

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

theorem wordPair.right {P : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    {e : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra}
    {v a : H →L[ℂ] H} {w b : K →L[ℂ] K}
    (h : wordPair P Q e v w a b) (d : P.toStarSubalgebra) :
    wordPair P Q e v w (a*d.val) (b*(e d).val) := by
  have hh := (h.adjoint.left (star d)).adjoint
  rw [map_star] at hh
  change wordPair P Q e (star (star v)) (star (star w))
    (star (star d.val*star a)) (star (star (e d).val*star b)) at hh
  simpa only [star_mul,star_star] using hh

theorem matched_lift (ht : t ≠ 0) (h : matchedCorner M ξ N η θ t)
    (hcover : ∀ q ∈ stateCentralizer M ξ, q ≠ 0 → star q = q → q*q = q →
      ∃ (n : ℕ) (a : Fin n → (stateCentralizer M ξ).toStarSubalgebra),
        ∑ i, (a i).val*q*star (a i).val = 1) :
    ∃ T : homogeneousSpace M ξ t ≃ₗ[ℂ] homogeneousSpace N η t,
      (∀ a b : homogeneousSpace M ξ t, centralGraph _ _ θ (star a.val*b.val) (star (T a).val*(T b).val) ∧
        centralGraph _ _ θ (a.val*star b.val) ((T a).val*star (T b).val)) ∧
      ∀ a b : (stateCentralizer M ξ).toStarSubalgebra,
        ∀ x y : homogeneousSpace M ξ t, y.val = a.val*x.val*b.val →
          (T y).val = (θ a).val*(T x).val*(θ b).val := by
  obtain ⟨v,w,hv,hn,hw,_,hr,_,hf,hs⟩ := matched_sandwich M ξ N η θ ht h
  have hne : v*star v ≠ 0 := by
    intro he
    rw [← mul_assoc,he,zero_mul] at hr
    exact hn hr.symm
  have hc : finiteCover (stateCentralizer M ξ) v :=
    hcover _ (eigen_products M ξ ht hv).2 hne (by rw [star_mul,star_star])
      (by rw [← mul_assoc,mul_assoc v (star v) v,hr])
  have hg := hf 1 1 ⟨1,rfl,by rw [map_one]; rfl⟩
  rw [mul_one,mul_one] at hg
  obtain ⟨T,hT⟩ := homogeneous_equiv M ξ N η θ ht hv hw hs hc (transfer_cover _ _ θ hg hc)
  refine ⟨T,fun a b => ⟨wordPair.left_inner hs (hT a) (hT b),
    wordPair.right_inner hf (hT a) (hT b)⟩,?_⟩
  intro a b x y he
  have hy := hT y
  rw [he] at hy
  exact wordPair.unique hs hy (((hT x).left a).right b)

end
end Entropy
