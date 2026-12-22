import Entropy.Matrix.EigenDivergence
import Entropy.Tree.Sublinear

namespace Entropy
open Finset Filter Real Topology
noncomputable section
variable {I ι : Type} [Fintype I] [DecidableEq ι] [Fintype ι] (q : I → ℝ)
local notation "W" => Finset (FreeGroup ι)

theorem eigen_entropy_scalar {G : Type} [DecidableEq G] (A : Finset G)
    (ht : ∑ i, q i = 1) (h : ∀ i j, q i = q j) : eigenEntropy q A = 0 := by
  apply sum_eq_zero
  intro x _
  obtain ⟨w,_,hw⟩ := mem_image.mp x.property
  have he (v : Config A I) : eigenLabel q A v = x := by
    apply Subtype.ext
    exact (prod_congr rfl (fun g _ => h (v g) (w g))).trans hw
  simp [eigenLaw,he,product_mass_total q A ht,negMulLog]

theorem eigen_sublinear (hr : 1 ≤ Fintype.card ι)
    (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1) :
    Tendsto (fun n => eigenEntropy q (ball ι n) / size (ball ι n)) atTop (𝓝 0) := by
  classical
  have hv := volume_top (ι := ι) (by exact_mod_cast hr)
  have hl := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (show Tendsto (fun n => size (ball ι n) + 1) atTop atTop from
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hv)
  have hu : Tendsto (fun n => (Fintype.card I : ℝ) * log (size (ball ι n) + 1) /
      size (ball ι n)) atTop (𝓝 0) := by
    simpa [Function.comp_def,← mul_div_assoc] using hl.const_mul (Fintype.card I : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · exact fun n => div_nonneg (eigen_entropy_bound q _ (fun i => (hq i).le) ht).1 (Nat.cast_nonneg _)
  · exact fun n => div_le_div_of_nonneg_right (eigen_entropy_bound q _ (fun i => (hq i).le) ht).2
      (Nat.cast_nonneg _)

open scoped Classical in
theorem eigen_free_rate (hr : 1 ≤ Fintype.card ι) (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1)
    (ha : Submodular (fun U : W => eigenEntropy q U))
    (hi : ∀ (i : ι) (U : W), eigenEntropy q (U.map (shift i).toEmbedding) = eigenEntropy q U) :
    f (ι := ι) (fun U => eigenEntropy q U) =
      if Fintype.card ι = 1 ∨ ∀ i j, q i = q j then 0 else ⊥ := by
  classical
  obtain ⟨h₁,h₂⟩ := (sublinear_balls ha hi).2 (eigen_sublinear q hr hq ht)
  split
  · next h =>
    rcases h with h|h
    · exact h₁ h
    · have he : (fun U : W => eigenEntropy q U) = fun U => size U * 0 :=
        funext fun U => by rw [eigen_entropy_scalar q U ht h,mul_zero]
      rw [he,bernoulli_f,EReal.coe_zero]
  · next h =>
    push Not at h
    obtain ⟨hn,i,j,hij⟩ := h
    obtain ⟨l,_,hl,he⟩ := h₂ (by omega)
    have hv : Tendsto (fun n => (ball ι n).card) atTop atTop :=
      (tendsto_natCast_atTop_iff (R := ℝ)).mp (volume_top (by exact_mod_cast hr))
    have hd : Tendsto (fun n => eigenEntropy q (ball ι n)) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨N,hN⟩ := (show ∃ N : ℕ, ∀ U : W, N ≤ U.card → b ≤ eigenEntropy q U from by
        rcases hij.lt_or_gt with e|e
        · exact eigen_entropy_diverges q hq ht i j e b
        · exact eigen_entropy_diverges q hq ht j i e b)
      exact (hv.eventually (eventually_ge_atTop N)).mono fun n h => hN _ h
    rw [he,tendsto_nhds_unique hl (EReal.tendsto_coe_atTop.comp hd)]
    apply EReal.mul_top_of_neg
    rw [← EReal.coe_zero,EReal.coe_lt_coe_iff]
    exact sub_neg.mpr (by exact_mod_cast (show 1 < Fintype.card ι by omega))

theorem subtract_volume_rate (a : W → ℝ) (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) (H : ℝ) :
    f (fun U => -size U * H + a U) = f a + ((-H : ℝ) : EReal) := by
  let c := fun U : W => -size U * H + a U
  have hc : Submodular c := by
    intro U V
    have he : size (U ∪ V) + size (U ∩ V) = size U + size V := by
      unfold size
      exact_mod_cast card_union_add_card_inter U V
    unfold c
    linarith [ha U V,congrArg (fun t => t * H) he]
  have hj : ∀ i U, c (U.map (shift i).toEmbedding) = c U := by
    intros
    simp only [c,hi,size,card_map]
  rw [f_ball hc hj,f_ball ha hi]
  apply split_infValue (ball_antitone hc hj) (ball_antitone ha hi)
  have he (n : ℕ) : F shift c (ball ι n) - F shift a (ball ι n) = -H := by
    have ht := F_size_mul shift _ (rooted_size (ball_rooted (ι := ι) n)) H
    unfold F c at *
    simp only [neg_mul,sum_add_distrib,sum_neg_distrib]
    linarith
  simp only [he]
  exact tendsto_const_nhds

end
end Entropy
