import Entropy.Matrix.ConjugationClosure

namespace Entropy
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  (q : I → ℝ) (hq : ∀ i, q i ≠ 0) (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k) (ξ : H)

include hq hj in
theorem product_modular_model (hd : Dense (⋃ A, Set.range (j A)))
    (hc : DenseRange (fun x => π x ξ)) (hn : ⟪ξ,ξ⟫_ℂ = 1)
    (hp : ∀ A i k, ⟪ξ,π (j A (single i k 1)) ξ⟫_ℂ =
      if i = k then (blockWeight q i : ℂ)^2 else 0) :
    ∃ m : ModularModel (vnData (normalClosure π)) H, m.ξ = ξ ∧
      (∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x) ∧
      ∀ A X, m.J (π (j A X) ξ) = π (j A (weightedStar (blockWeight q) X)) ξ := by
  obtain ⟨J,hf,hi,ha,he⟩ := product_conjugation q hq s j hj π ξ hd hc hp
  have hJ := anti_continuous J ha
  have h := product_commutation π J q hq s j hj ξ hd hc hJ he
  let m : ModularModel (vnData (normalClosure π)) H := {
    ξ := ξ
    norm := hn
    act := {
      toFun := fun a => a.val.toLinearMap
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    one := by intros; rfl
    mul := by intros; rfl
    adjoint := by
      intro a x y
      change ⟪x,(star a.val) y⟫_ℂ = ⟪a.val x,y⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    J := J
    invol := hi
    anti := ha
    fixed := hf
    commute := fun a b => conjugation_closure π J hJ hi h a.val b.val a.property b.property }
  exact ⟨m,rfl,fun _ _ => rfl,he⟩

include hq in
theorem product_modular_units (m : ModularModel (vnData (normalClosure π)) H)
    (hξ : m.ξ = ξ) (ha : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (he : ∀ A X, m.J (π (j A X) ξ) = π (j A (weightedStar (blockWeight q) X)) ξ)
    (hp : ∀ A i k, ⟪ξ,π (j A (single i k 1)) ξ⟫_ℂ =
      if i = k then (blockWeight q i : ℂ)^2 else 0)
    (A : Finset G) (i r k l : Config A I) :
    (modularPair m).form (normalInclusion π (j A (single k i 1)))
      (normalInclusion π (j A (single r l 1))) =
      if i = r ∧ k = l then (blockWeight q i : ℂ) * blockWeight q k else 0 := by
  rw [modular_formula,hξ]
  erw [ha,ha]
  change ⟪ξ,π (j A (single k i 1)) (m.J ((star (π (j A (single r l 1)))) ξ))⟫_ℂ = _
  rw [← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one]
  change ⟪ξ,π (j A (single k i 1)) (m.J (π (j A (single l r 1)) ξ))⟫_ℂ = _
  rw [he,weightedStar_single,map_one,mul_one,map_smul,map_smul,
    ContinuousLinearMap.smul_apply,map_smul,inner_smul_right,
    ← ContinuousLinearMap.mul_apply,← map_mul,← map_mul]
  by_cases h : i = r
  · subst r
    rw [single_mul_single_same,one_mul,hp]
    by_cases e : k = l
    · subst l
      simp only [ite_true,and_self]
      have hk : (blockWeight q k : ℂ) ≠ 0 := by exact_mod_cast blockWeight_ne q hq k
      field_simp
    · simp [e]
  · rw [single_mul_single_of_ne (1 : ℂ) k i r h,map_zero,map_zero]
    simp [h]

end
end Entropy
