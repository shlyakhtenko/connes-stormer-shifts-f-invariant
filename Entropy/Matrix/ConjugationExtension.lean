import Entropy.Matrix.Modular

namespace Entropy
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem extend_conjugation (s : H → H → Prop)
    (hd : Dense {x | ∃ y, s x y}) (hs : ∀ x y, s x y → s y x)
    (hi : ∀ x y z w, s x y → s z w → ⟪y,w⟫_ℂ = ⟪z,x⟫_ℂ) :
    ∃ J : H →ₗ⋆[ℂ] H, (∀ x y, s x y → J x = y) ∧
      (∀ x, J (J x) = x) ∧ ∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ := by
  let D := {x | ∃ y, s x y}
  have ex (x : D) : ∃ y, s x.val y := x.property
  choose f hf using ex
  have h (x y : D) : ⟪f x,f y⟫_ℂ = ⟪y.val,x.val⟫_ℂ := hi _ _ _ _ (hf x) (hf y)
  have his : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_pow]
    change (↑‖f x - f y‖ : ℂ)^2 = (↑‖x.val - y.val‖ : ℂ)^2
    erw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x - f y),
      ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x.val - y.val)]
    simp only [inner_sub_left,inner_sub_right,h]
    ring
  let j := hd.extend f
  have hj : Continuous j := (hd.uniformContinuous_extend his.uniformContinuous).continuous
  have he (x : D) : j x.val = f x := hd.extend_of_ind his.uniformContinuous x
  have hpair : ∀ x y, ⟪j x,j y⟫_ℂ = ⟪y,x⟫_ℂ := by
    refine hd.denseRange_val.induction_on₂ (p := fun x y => ⟪j x,j y⟫_ℂ = ⟪y,x⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    rw [he,he,h]
  have heq (x y : H) (hxy : s x y) : j x = y := by
    let a : D := ⟨x,y,hxy⟩
    change j a.val = y
    rw [he]
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,
      hi _ _ _ _ (hf a) (hf a),hi _ _ _ _ (hf a) hxy,
      hi _ _ _ _ hxy (hf a),hi _ _ _ _ hxy hxy]
    simp [a]
  have hinv (x : H) : j (j x) = x := by
    refine hd.denseRange_val.induction_on (p := fun x => j (j x) = x) x
      (isClosed_eq (by fun_prop) continuous_id) ?_
    intro y
    rw [he,heq _ _ (hs _ _ (hf y))]
  let J : H →ₗ⋆[ℂ] H := {
    toFun := j
    map_add' x y := by
      apply ext_inner_right ℂ
      intro z
      rw [← hinv z,inner_add_left,hpair,hpair,hpair,inner_add_right]
    map_smul' c x := by
      apply ext_inner_right ℂ
      intro z
      rw [← hinv z,inner_smul_left,hpair,hpair,inner_smul_right,starRingEnd_self_apply] }
  exact ⟨J,heq,hinv,hpair⟩

end
end Entropy
