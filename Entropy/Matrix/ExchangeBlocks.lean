import Entropy.Matrix.SpectralGeneration

namespace Entropy
open Matrix Finset
noncomputable section
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
  (q : I → ℝ) (L : T →L[ℂ] ℂ)
  (hc : ∀ A (i k : Config A I), blockWeight q i = blockWeight q k →
    ∀ x, L (tensorWord s i k * x) = L (x * tensorWord s i k))

include hj hc in
theorem exchange_diagonal {A : Finset G} (i k : Config A I)
    (he : blockWeight q i = blockWeight q k) :
    L (tensorWord s i i) = L (tensorWord s k k) := by
  have h := hc A i k he (tensorWord s k i)
  rw [← hj,← hj,← map_mul,← map_mul,single_mul_single_same,single_mul_single_same,
    one_mul,hj,hj] at h
  exact h

include hj hc in
theorem central_off_diagonal {A : Finset G} (i k : Config A I) (he : i ≠ k) :
    L (tensorWord s i k) = 0 := by
  have h := hc A i i rfl (tensorWord s i k)
  rw [← hj,← hj,← map_mul,← map_mul,single_mul_single_same,single_mul_single_of_ne _ _ _ _ he.symm,
    one_mul,hj,map_zero,map_zero] at h
  exact h

include hj hc in
theorem exchange_blocks {A B : Finset G} (hd : Disjoint A B) (e : A ≃ B)
    (i : Config A I) :
    L (tensorWord s i i) =
      L (tensorWord s (i ∘ e.symm) (i ∘ e.symm)) := by
  let f : Config A I ≃ Config B I := e.arrowCongr (Equiv.refl I)
  have hf (x : Config A I) : blockWeight q (f x) = blockWeight q x :=
    e.symm.prod_comp (fun g => q (x g))
  have hu (U : Finset G) : ∑ x : Config U I, tensorWord s x x = 1 := by
    simp_rw [← hj]
    rw [← map_sum,Matrix.sum_single_one,map_one]
  have h (x : Config A I) :
      L (tensorWord s i i * tensorWord s (f x) (f x)) =
      L (tensorWord s x x * tensorWord s (f i) (f i)) := by
    rw [← word_split s hd rfl,← word_split s hd rfl]
    apply exchange_diagonal s j hj q L hc
    rw [← Complex.ofReal_inj,blockWeight_split,blockWeight_split,hf,hf,mul_comm]
  change _ = L (tensorWord s (f i) (f i))
  have H := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [← map_sum,← map_sum,← mul_sum,← sum_mul,
    f.sum_comp (fun x => tensorWord s x x),hu,hu,mul_one,one_mul] at H
  exact H

open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ η : H)
  (hL : ∀ x, L x = ⟪η,π x ξ⟫_ℂ)
  (hd : Dense (⋃ A, Set.range (j A))) (hg : DenseRange (fun x => π x ξ))
  (d : I → ℂ)
  (hp : ∀ A (i k : Config A I), ⟪ξ,π (tensorWord s i k) ξ⟫_ℂ =
    if i = k then configMass d i else 0)

include hj hp in
theorem independent_projection {A B : Finset G} (h : Disjoint A B)
    (X : Matrix (Config A I) (Config A I) ℂ) (i : Config B I) :
    ⟪π (j A X) ξ,π (tensorWord s i i) ξ⟫_ℂ = configMass d i * ⟪π (j A X) ξ,ξ⟫_ℂ := by
  have he (Y : Matrix (Config A I) (Config A I) ℂ) :
      ⟪ξ,π (j A Y * tensorWord s i i) ξ⟫_ℂ = configMass d i * ⟪ξ,π (j A Y) ξ⟫_ℂ := by
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy =>
      simp only [map_add,add_mul,ContinuousLinearMap.add_apply,inner_add_right,hx,hy,mul_add]
    | h_std_basis a b t =>
      have hz : j A (single a b t) = t • tensorWord s a b := by
        rw [← hj,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hz,smul_mul_assoc,← word_split s h rfl,map_smul,map_smul,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right,
        inner_smul_right,hp,hp,mass_split]
      simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq,and_true]
      split <;> ring
  specialize he (star X)
  rw [map_mul,map_star,map_star,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right] at he
  exact he

include hj hp hc hL hd hg in
theorem exchange_scalar [Infinite G] {A : Finset G} (i : Config A I) :
    L (tensorWord s i i) = configMass d i * ⟪η,ξ⟫_ℂ := by
  let c := configMass d i
  let z := L (tensorWord s i i)
  have hπ : Continuous π := by fun_prop
  have h (v : H) : ‖z - c * ⟪η,ξ⟫_ℂ‖ ≤ ‖η - v‖ * (Real.sqrt c.re + ‖c • ξ‖) := by
    refine hg.induction_on (p := fun v => ‖z - c * ⟪η,ξ⟫_ℂ‖ ≤
      ‖η - v‖ * (Real.sqrt c.re + ‖c • ξ‖)) v (isClosed_le continuous_const (by fun_prop)) ?_
    intro x
    refine hd.denseRange_val.induction_on (p := fun x => ‖z - c * ⟪η,ξ⟫_ℂ‖ ≤
      ‖η - π x ξ‖ * (Real.sqrt c.re + ‖c • ξ‖)) x (isClosed_le continuous_const (by fun_prop)) ?_
    rintro ⟨x,hx⟩
    obtain ⟨U,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨X,rfl⟩ := hx
    obtain ⟨B,hB,hcard⟩ := (A ∪ U).finite_toSet.infinite_compl.exists_subset_card_eq A.card
    have h₁ : Disjoint A B := disjoint_left.mpr fun _ ha hb => hB hb (mem_union_left U ha)
    have h₂ : Disjoint U B := disjoint_left.mpr fun _ hu hb => hB hb (mem_union_right A hu)
    let e := equivOfCardEq hcard.symm
    let k : Config B I := i ∘ e.symm
    let y := π (tensorWord s k k) ξ
    have hk : configMass d k = c := e.symm.prod_comp (fun a => d (i a))
    have hz : z = ⟪η,y⟫_ℂ := (exchange_blocks s j hj q L hc h₁ e i).trans (hL _)
    have hy : ‖y‖ = Real.sqrt c.re := by
      have hy' : ⟪y,y⟫_ℂ = c := by
        unfold y
        rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.mul_apply,← map_star,← map_mul,← hj,← map_star,← map_mul,
          star_eq_conjTranspose,conjTranspose_single,star_one,single_mul_single_same,one_mul,
          hj,hp,if_pos rfl,hk]
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),hy']
      rfl
    have hv : ⟪π (j U X) ξ,y⟫_ℂ = c * ⟪π (j U X) ξ,ξ⟫_ℂ := by
      rw [← hk]
      exact independent_projection s j hj π ξ d hp h₂ X k
    have he : z - c * ⟪η,ξ⟫_ℂ = ⟪η - π (j U X) ξ,y - c • ξ⟫_ℂ := by
      rw [hz,inner_sub_left,inner_sub_right,inner_sub_right,hv,inner_smul_right,inner_smul_right]
      ring
    rw [he,← hy]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
  simpa [z,c,sub_eq_zero] using h η

end
end Entropy
