import Entropy.Matrix.MarginalStrong
import Entropy.Matrix.DirectedOrbitApprox
import Entropy.Matrix.ProductExhaustion
namespace Entropy
open Matrix VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (S : TensorSystem G T) (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (q : I → ℝ) (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hr : ∀ A, (j A).range = (S.incl A).range)
  (he : ∀ A i k, stateEigen (normalClosure π) ξ ((blockWeight q i / blockWeight q k)^2)
      (π (j A (single i k 1))))

include hr he in
theorem subset_central_approx (V : Set G)
    (x : H →L[ℂ] H) (hx : x ∈ stateCentralizer (normalClosure π) ξ)
    (hv : x ∈ sitesJoin (leftSites S π) V) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Finset G, ↑A ⊆ V ∧ ∃ y ∈ sitesJoin (leftSites S π) A,
      y ∈ stateCentralizer (normalClosure π) ξ ∧ ‖(x-y) ξ‖ < ε := by
  classical
  let W := leftSites S π
  let B := fun F : Finset G => sitesJoin W (↑(F.filter (· ∈ V)) : Set G)
  have hm : Monotone B := fun _ _ h => sitesJoin_mono W (Finset.coe_subset.mpr
    (Finset.filter_subset_filter _ h))
  have hv' : sitesJoin W V ≤ sSup (Set.range B) := by
    apply (sitesJoin_le _).mpr
    intro i hi
    have h : W i ≤ B {i} := (sitesJoin_le W).mp le_rfl i (by simp [hi])
    exact h.trans (le_sSup (Set.mem_range_self _))
  obtain ⟨F,b,hb,h⟩ := directed_vector_approx B hm ξ (hv' hv) ε hε
  let A := F.filter (· ∈ V)
  have eA : sitesJoin W A = representedBlock (π.comp (j A)) :=
    image_block (left_site_image S π) A (j A) (hr A) (π.comp (j A)) rfl
  change b ∈ sitesJoin W A at hb
  rw [eA,represented_block] at hb
  obtain ⟨X,rfl⟩ := hb
  change ‖(x - π (j A X)) ξ‖ < ε at h
  obtain ⟨Y,hy,ho⟩ := local_eigen_part π ξ q j he A X 1
  refine ⟨A,fun _ ha => (Finset.mem_filter.mp ha).2,π (j A Y),?_,(central_as_eigen _ _).mpr hy,?_⟩
  · rw [eA,represented_block]; exact ⟨Y,rfl⟩
  have h0 := (central_as_eigen _ _).mp hx
  have hs : stateEigen (normalClosure π) ξ 1 (x - π (j A Y)) :=
    (homogeneousSpace (normalClosure π) ξ 1).sub_mem h0 hy
  have e := ho _ hs
  have e' := inner_neg_right (𝕜 := ℂ) (π (j A X) ξ - π (j A Y) ξ) ((x - π (j A Y)) ξ)
  rw [e,neg_zero,ContinuousLinearMap.sub_apply,neg_sub] at e'
  rw [ContinuousLinearMap.sub_apply]
  have k := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e'
  rw [sub_add_sub_cancel, norm_sub_rev (π (j A Y) ξ) (x ξ)] at k
  rw [ContinuousLinearMap.sub_apply,norm_sub_rev] at h
  nlinarith [sq_nonneg ‖π (j A X) ξ - π (j A Y) ξ‖,norm_nonneg (π (j A X) ξ - x ξ)]


include hr he in
theorem subset_contractions (V : Set G)
    (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H))
    (hx : u ∈ stateCentralizer (normalClosure π) ξ)
    (hv : u ∈ sitesJoin (leftSites S π) V) :
    ∃ w : ℕ → (stateCentralizer (normalClosure π) ξ).toStarSubalgebra,
      (∀ n, ‖w n‖ ≤ 1) ∧
      (∀ n, ∃ A : Finset G, ↑A ⊆ V ∧ (w n).val ∈ sitesJoin (leftSites S π) A) ∧
      Tendsto (fun n => ‖(u-(w n).val) ξ‖) atTop (𝓝 0) := by
  let C := stateCentralizer (normalClosure π) ξ
  have h (n : ℕ) : ∃ w : C.toStarSubalgebra, ‖w‖ ≤ 1 ∧
      (∃ A : Finset G, ↑A ⊆ V ∧ w.val ∈ sitesJoin (leftSites S π) A) ∧
      ‖(u-w.val) ξ‖ ≤ 2 * (1/((n:ℝ)+1)) := by
    obtain ⟨A,hA,y,hy,hc,he'⟩ := subset_central_approx S π ξ q j hr he V u hx hv
      (1/((n:ℝ)+1)) (by positivity)
    let B := sitesJoin (leftSites S π) A ⊓ C
    obtain ⟨w,hw,hn,hl⟩ := polar_local_bound (normalClosure π) ξ hu
      ((stateCentralizer_iff _ _ _).mp hx).1 B inf_le_right (vn_inf_mem hy hc)
    exact ⟨⟨w,(inf_le_right : B ≤ C) hw⟩,hn,⟨A,hA,(inf_le_left : B ≤ _) hw⟩,
      hl.trans (mul_le_mul_of_nonneg_left he'.le (by norm_num))⟩
  choose w hw hs hl using h
  exact ⟨w,hw,hs,squeeze_zero (fun _ => norm_nonneg _) hl
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ))⟩
end
end Entropy
