import Entropy.Matrix.JointMass

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open scoped Kronecker
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor N g)
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
  (v : H) (hv : ‖v‖ = 1)

variable (h : A ≤ N.commutant)
  (hd : ∀ a b, a ≠ b → vecForm v (siteUnit g a b) = 0)

include hg ht hd in
omit [Nonempty I] [Nonempty J] in
theorem joint_reference_unit (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (hp : ∀ X, ∀ y ∈ N, ψ (f X*y) = siteTrace I X * vecForm v y)
    (p r : I × J) :
    ψ (siteUnit j p r) = if p = r then (↑(siteMass g v p.2 / Fintype.card I) : ℂ) else 0 := by
  obtain ⟨i,a⟩ := p
  obtain ⟨k,b⟩ := r
  rw [joint_site_unit f g j ht]
  have he := hp (single i k 1) _ (unit_mem_factor g hg a b)
  change ψ (siteUnit f i k * siteUnit g a b) = _ at he
  rw [he]
  by_cases hi : i = k
  · subst k
    by_cases ha : a = b
    · subst b
      simp [siteTrace,mass_form,div_eq_mul_inv,mul_comm]
    · simp [hd _ _ ha,ha]
  · simp [hi,siteTrace,trace_single_eq_of_ne i k _ hi]

include ht hf hg hj hv h hd in
theorem matrix_trace_difference :
    siteDivergence f v (A ⊔ N) = siteDivergence j v (A ⊔ N) -
      Real.log (Fintype.card J) + spectralSum (siteMass g v) := by
  obtain ⟨z,_,hp⟩ := trace_product f hf h v hv
  have he := (trace_reference_integral f hf v hv h (productForm f v z) hp).2
  let q := fun p : I × J => siteMass g v p.2 / Fintype.card I
  have hn : ∀ p, 0 ≤ q p := fun _ => div_nonneg (sq_nonneg _) (by positivity)
  have hs : ∀ p, 0 < siteMass j v p → 0 < q p :=
    fun p h₁ => div_pos (joint_site_support f g j ht v p h₁) (by positivity)
  have hm := matrix_reference j hj v hv _ q hn hs
    (joint_reference_unit f g hg j ht v hd _ hp)
  unfold q at hm
  rw [joint_log_sum f g j ht v hv,Fintype.card_prod,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),he] at hm
  linarith

variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]
  (l : Matrix L L ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hl : representsFactor (A ⊔ N) l)

set_option maxHeartbeats 850000 in
include hf hg hv h hl in
theorem matrix_divergence_difference :
    siteDivergence f v (A ⊔ N) =
      siteDivergence l v (A ⊔ N) - siteDivergence g v N := by
  let D := vectorDensity g v hv
  let e := (Unitary.conjStarAlgAut ℂ (Matrix J J ℂ) (eigenRotation D)).symm
  let b := rechart g e
  have hb : representsFactor N b := rechart_factor g hg e
  have he (i k : J) : vecForm v (siteUnit b i k) =
      if i = k then (weights D i : ℂ) else 0 := rotated_unit g v hv i k
  have hw : siteMass b v = weights D := by
    funext i
    apply Complex.ofReal_injective
    rw [← mass_form,he,if_pos rfl]
  have hz (i k : J) (hik : i ≠ k) : vecForm v (siteUnit b i k) = 0 := by rw [he,if_neg hik]
  obtain ⟨m,hm,htm⟩ := commuting_join h f b hf hb
  rw [matrix_trace_difference f hf b hb m hm htm v hv h hz,
    divergence_coordinates m hm l hl v hv,hw,matrix_divergence g hg v hv]
  unfold vonEntropy
  ring

end
end Entropy
