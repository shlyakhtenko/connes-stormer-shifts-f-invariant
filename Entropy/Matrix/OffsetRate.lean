import Entropy.Matrix.OffsetInterval
import Entropy.Matrix.OffsetEntropy
namespace Entropy
open Filter Topology FreeGroup Finset
noncomputable section
set_option maxHeartbeats 1300000
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (α : Γ →* (M ≃⋆ₐ[ℂ] M))
  (hp : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
  {I : D → Type} [∀ A, Fintype (I A)] [∀ A, DecidableEq (I A)] [∀ A, Nonempty (I A)]
  [Subsingleton (I ∅)] (u : ChannelFamily M I)
  (hu : ∀ g, Translates u (Equiv.mulLeft g) (α g))

include hu hp in
theorem line_marginal :
    let a := lineEntropy p u
    Submodular a ∧ (∀ g U, a (leftSet g U) = a U) ∧ a ∅ = 0 ∧
      Tendsto (fun n : ℕ => a (lineBlock n) / n) atTop (𝓝 (f a).toReal) := by
  intro a
  have h := (pair_law (twoSite_submodular p u u)
    (fun g => twoSite_invariant p u u (Equiv.mulLeft g) (α g) (hp g) (hu g) (hu g))).first
  have he : (fun A => pairEval (twoSiteEntropy p u u) A ∅) = a := funext (twoSite_first p u u)
  have hs : Submodular a := he ▸ h.1
  have hi : ∀ g U, a (leftSet g U) = a U := by rw [← he]; exact h.2
  have hz : a ∅ = 0 := line_empty_entropy p (u.ch ∅)
  exact ⟨hs,hi,hz,(line_limit hs hi hz (line_entropy_lower p u)).2.1⟩

theorem offset_rate_ge {a b : D → ℝ} {n : ℕ} [NeZero n]
    (hi : ∀ g U, a (leftSet g U) = a U)
    (ha : Tendsto (fun k : ℕ => a (lineBlock k) / k) atTop (𝓝 (f a).toReal))
    (hb : Tendsto (fun k : ℕ => b (lineBlock k) / k) atTop (𝓝 (f b).toReal))
    (he : ∀ A, lineBlock n ⊆ A → b A = spectralSum (fun _ : ZMod n => (n : ℝ)⁻¹) +
      ∑ k : ZMod n, (n : ℝ)⁻¹ * a (offsetCover k A)) :
    (f a).toReal ≤ (f b).toReal := by
  have ht : Tendsto (fun m : ℕ => n*m) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    exact fun m => Nat.le_mul_of_pos_left m (NeZero.pos n)
  apply le_of_tendsto_of_tendsto (ha.comp ht) (hb.comp ht)
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : lineBlock n ⊆ lineBlock (n*m) :=
    image_mono (fun k : ℕ => of () ^ k) (range_mono (Nat.le_mul_of_pos_right n hm))
  rw [he _ h]
  simp_rw [offset_interval,hi]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : ∑ _ : ZMod n, (n : ℝ)⁻¹ = 1 := by
    rw [sum_const,card_univ,offset_count,nsmul_eq_mul,mul_inv_cancel₀ hn]
  rw [← sum_mul,hs,one_mul]
  exact le_add_of_nonneg_left (spectral_nonneg (fun _ => by positivity) hs)
end
end Entropy
