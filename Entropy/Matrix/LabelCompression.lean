import Entropy.Matrix.LabelPinching
import Entropy.Matrix.ProductCompression

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {I K H : Type} [Fintype I] [DecidableEq I] [DecidableEq K]
  {T M : AlgebraData} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (r : I → K) (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (j : Matrix I I ℂ →⋆ₐ[ℂ] T)
  (o : I) (ξ : H)

theorem column_label_action (k : K) (i : I) :
    π (j (labelProjection r k)) (columnVector π j o ξ i) =
      if r i = k then columnVector π j o ξ i else 0 := by
  have h : labelProjection r k * single i o (1 : ℂ) =
      if r i = k then single i o 1 else 0 := by
    ext a b
    by_cases ha : i = a
    · subst a
      by_cases e : r i = k <;> simp [labelProjection,Matrix.diagonal_mul,e]
    · split <;> simp [labelProjection,Matrix.diagonal_mul,ha]
  unfold columnVector
  rw [← ContinuousLinearMap.mul_apply,← map_mul,← map_mul,h]
  split <;> simp

theorem column_off_label (a : H →L[ℂ] H)
    (hc : ∀ k, Commute a (π (j (labelProjection r k)))) (i l : I) (h : r i ≠ r l) :
    ⟪columnVector π j o ξ i,a (columnVector π j o ξ l)⟫_ℂ = 0 := by
  have he : star (labelProjection r (r i)) = labelProjection r (r i) := by
    ext u v
    by_cases e : u = v
    · subst v
      simp [labelProjection]
    · simp [labelProjection,e,Ne.symm e]
  have hi := column_label_action r π j o ξ (r i) i
  rw [if_pos rfl] at hi
  rw [← hi,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← map_star,← map_star,he,
    ← ContinuousLinearMap.mul_apply,← (hc _).eq,ContinuousLinearMap.mul_apply,
    column_label_action,if_neg (Ne.symm h),map_zero,inner_zero_right]

omit [DecidableEq K] in
theorem column_same_label (a : H →L[ℂ] H)
    (hc : ∀ i k : I, r i = r k → Commute a (π (j (single i k 1))))
    (i k : I) (h : r i = r k) :
    ⟪columnVector π j o ξ i,a (columnVector π j o ξ i)⟫_ℂ =
      ⟪columnVector π j o ξ k,a (columnVector π j o ξ k)⟫_ℂ := by
  have he := column_action π j o ξ i k k
  rw [if_pos rfl] at he
  rw [← he,← ContinuousLinearMap.mul_apply,(hc i k h).eq,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
    he,column_action,if_pos rfl]

omit [DecidableEq K] in
theorem central_column_labels (a : H →L[ℂ] H)
    (hc : ∀ i k : I, r i = r k → Commute a (π (j (single i k 1)))) :
    ∃ f : K → ℂ, ∀ i k : I,
      ⟪columnVector π j o ξ i,a (columnVector π j o ξ k)⟫_ℂ =
        diagonal (f ∘ r) i k := by
  classical
  let v := columnVector π j o ξ
  let f := fun k => if h : ∃ i, r i = k then ⟪v h.choose,a (v h.choose)⟫_ℂ else 0
  refine ⟨f,fun i k => ?_⟩
  by_cases e : i = k
  · subst k
    rw [diagonal_apply_eq,Function.comp_apply]
    have hi : ∃ l, r l = r i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos hi]
    exact column_same_label r π j o ξ a hc i _ hi.choose_spec.symm
  · rw [diagonal_apply_ne _ e]
    apply column_off_label (id : I → I) π j o ξ a _ i k e
    intro l
    have h : labelProjection (id : I → I) l = single l l 1 := by
      ext x y
      simp only [labelProjection,diagonal_apply,single_apply,id_eq]
      split_ifs <;> grind
    rw [h]
    exact hc l l rfl

variable (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (ω : T →L[ℂ] ℂ) (q : I → ℂ)

theorem label_compression
    (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a)
    (hp : ∀ i k, ω (j (single i k 1)) = if i = k then q i else 0)
    (hu : ω 1 = 1) (hd : Dense (Submodule.span ℂ (separatedWords j ω q) : Set T))
    (hn : ∀ a, ρ a ∈ normalClosure π) :
    ∃ E : Channel M (fullMatrix I),
      (∀ (a : M) (Y Z : Matrix I I ℂ),
        ⟪π (j Y) ξ,π (j (E a)) (π (j Z) ξ)⟫_ℂ = ⟪π (j Y) ξ,ρ a (π (j Z) ξ)⟫_ℂ) ∧
      (∀ a, (∀ k, Commute (ρ a) (π (j (labelProjection r k)))) → pinch r (E a) = E a) ∧
      (∀ a, (∀ i k, r i = r k → Commute (ρ a) (π (j (single i k 1)))) →
        ∃ f : K → ℂ, E a = diagonal (f ∘ r)) := by
  obtain ⟨o,c,hc⟩ := column_choice π ξ j ω q hw hp hu
  let v := columnVector π j o (c • ξ)
  obtain ⟨hv,h,hr⟩ := normalized_column π ξ j ω q hw hp hd o c hc
  refine ⟨compressChannel ρ v hv,fun a =>
    word_compression_fixed π j ξ v q h hr (ρ a) (hn a) _ (fun _ _ => rfl),?_,?_⟩
  · intro a ha
    ext i k
    rw [pinch_entry]
    split
    · rfl
    next e => exact (column_off_label r π j o (c • ξ) (ρ a) ha i k e).symm
  · intro a ha
    obtain ⟨f,hf⟩ := central_column_labels r π j o (c • ξ) (ρ a) ha
    exact ⟨f,Matrix.ext hf⟩

end
end Entropy
