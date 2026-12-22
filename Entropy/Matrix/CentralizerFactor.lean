import Entropy.Matrix.ExchangeBlocks

namespace Entropy
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
  (q : I → ℝ)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (hd : Dense (⋃ A, Set.range (j A))) (hg : DenseRange (fun x => π x ξ))
  (d : I → ℂ)
  (hp : ∀ A (i k : Config A I), ⟪ξ,π (tensorWord s i k) ξ⟫_ℂ =
    if i = k then configMass d i else 0)

theorem cyclic_separates (m : ModularModel (vnData (normalClosure π)) H) (hm : m.ξ = ξ)
    (ha : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (h : DenseRange (fun x => π x ξ)) (a : H →L[ℂ] H) (hmem : a ∈ normalClosure π)
    (hz : a ξ = 0) : a = 0 := by
  have ht := anti_continuous m.J m.anti
  have he (v : H) : a (m.J v) = 0 := by
    refine h.induction_on (p := fun x => a (m.J x) = 0) v (isClosed_eq (by fun_prop) continuous_const) ?_
    intro x
    have hc := m.commute ⟨a,hmem⟩ (normalInclusion π x) m.ξ
    rw [m.fixed,hm] at hc
    erw [ha,ha,ha,ha] at hc
    change a (m.J (π x ξ)) = m.J (π x (m.J (a ξ))) at hc
    simpa only [hz,map_zero] using hc
  apply ContinuousLinearMap.ext
  intro v
  simpa only [m.invol] using he (m.J v)

include hj hd hg hp in
theorem exchange_factor [Infinite G]
    (m : ModularModel (vnData (normalClosure π)) H) (hm : m.ξ = ξ)
    (ha : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (hw : ∀ A (i k : Config A I), blockWeight q i = blockWeight q k →
      π (tensorWord s i k) ∈ stateCentralizer (normalClosure π) ξ)
    (a : H →L[ℂ] H) (hmem : a ∈ normalClosure π)
    (hc : ∀ b ∈ stateCentralizer (normalClosure π) ξ, Commute a b) :
    ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  let L : T →L[ℂ] ℂ := {
    toFun := fun x => ⟪a ξ,π x ξ⟫_ℂ
    map_add' := by intros; simp
    map_smul' := by intros; simp
    cont := by fun_prop }
  have hL (x : T) : L x = ⟪a ξ,π x ξ⟫_ℂ := rfl
  let N := normalClosure π
  have htr (A) (i k : Config A I) (he : blockWeight q i = blockWeight q k) (x : T) :
      L (tensorWord s i k * x) = L (x * tensorWord s i k) := by
    let b := π (tensorWord s i k)
    have hb := hw A i k he
    have hcomm : Commute (star a) b := by
      simpa only [star_star] using (hc (star b)
        ((stateCentralizer N ξ).toStarSubalgebra.star_mem' hb)).star_star
    have h₁ := ((stateCentralizer_iff N ξ b).mp hb).2 (star a * π x)
      (N.mul_mem (N.toStarSubalgebra.star_mem' hmem) (normalInclusion π x).property)
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,← mul_assoc,
      ← hcomm.eq,mul_assoc,mul_assoc] at h₁
    rw [hL,hL,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply,map_mul,map_mul]
    exact h₁
  let c := conj ⟪a ξ,ξ⟫_ℂ
  have hs (x : T) : L x = ⟪a ξ,ξ⟫_ℂ * ⟪ξ,π x ξ⟫_ℂ := by
    refine hd.denseRange_val.induction_on (p := fun x => L x = ⟪a ξ,ξ⟫_ℂ * ⟪ξ,π x ξ⟫_ℂ)
      x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨x,hx⟩
    obtain ⟨U,hu⟩ := Set.mem_iUnion.mp hx
    obtain ⟨X,rfl⟩ := hu
    change L (j U X) = ⟪a ξ,ξ⟫_ℂ * ⟪ξ,π (j U X) ξ⟫_ℂ
    clear hx
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => simp only [map_add,ContinuousLinearMap.add_apply,inner_add_right,hx,hy,mul_add]
    | h_std_basis i k t =>
      have hz : j U (single i k t) = t • tensorWord s i k := by
        rw [← hj,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hz,map_smul,map_smul,ContinuousLinearMap.smul_apply,inner_smul_right,hp,smul_eq_mul]
      split
      · next he =>
        subst k
        rw [exchange_scalar s j hj q L htr π ξ (a ξ) hL hd hg d hp]
        ring
      · next he =>
        rw [central_off_diagonal s j hj q L htr i k he]
        ring
  have hv : a ξ = c • ξ := by
    apply ext_inner_right ℂ
    intro v
    refine hg.induction_on (p := fun x => ⟪a ξ,x⟫_ℂ = ⟪c • ξ,x⟫_ℂ) v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    rw [inner_smul_left,show conj c = ⟪a ξ,ξ⟫_ℂ from star_star _]
    exact hs x
  refine ⟨c,sub_eq_zero.mp (cyclic_separates π ξ m hm ha hg _
    (N.sub_mem hmem (N.toStarSubalgebra.smul_mem N.one_mem c)) ?_)⟩
  simp [hv]

end
end Entropy
