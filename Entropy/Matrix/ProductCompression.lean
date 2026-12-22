import Entropy.Matrix.Slices

namespace Entropy
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {T : AlgebraData} {I H : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (j : Matrix I I ℂ →⋆ₐ[ℂ] T)
  (ω : T →L[ℂ] ℂ) (q : I → ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a)

include hw in
theorem word_slice (x : T) (i k l m : I) :
    ⟪wordVector π j ξ i k,π x (wordVector π j ξ l m)⟫_ℂ = sliceEntry j ω i k l m x := by
  unfold wordVector sliceEntry
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
    ← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    ← map_mul,← map_mul,mul_assoc,hw]

include hw in
theorem normalized_column (hp : ∀ i k, ω (j (single i k 1)) = if i = k then q i else 0)
    (hd : Dense (Submodule.span ℂ (separatedWords j ω q) : Set T))
    (o : I) (c : ℂ) (hc : (conj c * c) * q o = 1) :
    let v := columnVector π j o (c • ξ)
    (∀ i k, ⟪v i,v k⟫_ℂ = if i = k then 1 else 0) ∧
    (∀ b i k l m, ⟪wordVector π j ξ i k,π b (wordVector π j ξ l m)⟫_ℂ =
      (if k = m then q k else 0) * ⟪v i,π b (v l)⟫_ℂ) ∧
    (∀ X i l, ⟪v i,π (j X) (v l)⟫_ℂ = X i l) := by
  intro v
  have hv : ⟪c • ξ,π (j (single o o 1)) (c • ξ)⟫_ℂ = 1 := by
    rw [map_smul,inner_smul_left,inner_smul_right,hw,hp,if_pos rfl,← mul_assoc,hc]
  refine ⟨column_orthonormal π j o _ hv,?_,?_⟩
  · intro b i k l m
    have he (a : I) : v a = c • wordVector π j ξ a o :=
      map_smul (π (j (single a o 1))) c ξ
    rw [he,he,map_smul,inner_smul_left,inner_smul_right,word_slice π ξ j ω hw,
      word_slice π ξ j ω hw]
    calc
      _ = (conj c * c) * (q o * sliceEntry j ω i k l m b) := by rw [← mul_assoc,hc,one_mul]
      _ = _ := by rw [slice_identity j ω q hd i k l m o]; ring
  · obtain ⟨E,hE,h⟩ := column_retract π j o _ hv
    intro X i l
    exact (h (j X) i l).symm.trans (congrArg (fun a : Matrix I I ℂ => a i l) (hE X))

include hw in
theorem column_choice (hp : ∀ i k, ω (j (single i k 1)) = if i = k then q i else 0)
    (hu : ω 1 = 1) : ∃ o : I, ∃ c : ℂ, (conj c * c) * q o = 1 := by
  have hsum : ∑ i, q i = 1 := by
    have h : ∀ i, q i = ω (j (single i i 1)) := fun i => by rw [hp,if_pos rfl]
    simp_rw [h]
    rw [← map_sum,← map_sum,Matrix.sum_single_one,map_one,hu]
  obtain ⟨o,_,ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  let v := wordVector π j ξ o o
  have he : q o = (‖v‖ : ℂ)^2 := by
    have h := word_slice π ξ j ω hw 1 o o o o
    rw [map_one,ContinuousLinearMap.one_apply,sliceEntry,mul_one,← map_mul,
      single_mul_single_same,one_mul,hp,if_pos rfl,inner_self_eq_norm_sq_to_K] at h
    exact h.symm
  have hn : (‖v‖ : ℂ) ≠ 0 := fun h => ho (by rw [he,h]; norm_num)
  refine ⟨o,(‖v‖ : ℂ)⁻¹,?_⟩
  rw [he,map_inv₀,Complex.conj_ofReal]
  field_simp

variable {M : AlgebraData} (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))

include hw in
theorem product_compression
    (hp : ∀ i k, ω (j (single i k 1)) = if i = k then q i else 0)
    (hu : ω 1 = 1) (hd : Dense (Submodule.span ℂ (separatedWords j ω q) : Set T))
    (hn : ∀ a, ρ a ∈ normalClosure π) :
    ∃ E : Channel M (fullMatrix I), ∀ (a : M) (Y Z : Matrix I I ℂ),
      ⟪π (j Y) ξ,π (j (E a)) (π (j Z) ξ)⟫_ℂ = ⟪π (j Y) ξ,ρ a (π (j Z) ξ)⟫_ℂ := by
  obtain ⟨o,c,hc⟩ := column_choice π ξ j ω q hw hp hu
  let v := columnVector π j o (c • ξ)
  obtain ⟨hv,h,hr⟩ := normalized_column π ξ j ω q hw hp hd o c hc
  exact ⟨compressChannel ρ v hv,fun a =>
    word_compression_fixed π j ξ v q h hr (ρ a) (hn a) _ (fun _ _ => rfl)⟩

end
end Entropy
