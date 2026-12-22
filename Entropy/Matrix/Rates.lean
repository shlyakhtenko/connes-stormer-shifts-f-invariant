import Entropy.Channel.Normalization
import Entropy.Tree.ConditionalLimit

namespace Entropy
open Finset Filter Topology
variable {ι : Type} [DecidableEq ι]
local notation "W" => Finset (FreeGroup ι)

theorem bernoulli_nested {K : W → W → ℝ} (hk : PairLaw K) {H J : ℝ}
    (hr : ∀ U, K ∅ U = size U * H) (hj : ∀ U, K U U = size U * J)
    {A B : W} (hab : A ⊆ B) :
    K A B - K ∅ B = size A * (J - H) := by
  have hu : A ∪ (B \ A) = B := by ext; simp; grind
  have hd : A ∩ (B \ A) = ∅ := by ext; simp
  have hsub : B \ A ⊆ B := sdiff_subset
  have up := hk.sub A A ∅ (B \ A)
  rw [union_empty, hu, inter_empty, hd, hj A, hr, hr] at up
  have lo := hk.sub A B (B \ A) (B \ A)
  rw [hu, union_eq_left.mpr hsub, hd, inter_eq_right.mpr hsub, hj, hr, hj] at lo
  have hc : size (B \ A) + size A = size B := by
    unfold size
    exact_mod_cast card_sdiff_add_card_eq_card hab
  rw [hr]
  simp only [size, card_empty, Nat.cast_zero, zero_mul] at up lo hc ⊢
  rw [← hc] at lo ⊢
  linarith

theorem bernoulli_conditional {K : W → W → ℝ} (hk : PairLaw K) {H J : ℝ}
    (hr : ∀ U, K ∅ U = size U * H) (hj : ∀ U, K U U = size U * J)
    {c : W → ℝ} (hc : Conditional (fun B A => K A B) c) :
    c = fun A => size A * (J - H) := by
  funext A
  apply tendsto_nhds_unique (hc A)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop A] with B hab
  exact (bernoulli_nested hk hr hj hab).symm

variable [Fintype ι]

theorem bernoulli_f (H : ℝ) : f (fun U : W => size U * H) = (H : EReal) := by
  letI : Nonempty {A : W // Rooted A} := ⟨⟨_, ball_rooted (ι := ι) 0⟩⟩
  unfold f
  have he (A : {A : W // Rooted A}) := F_size_mul shift _ (rooted_size A.property) H
  simp only [he, iInf_const]

theorem bernoulli_value {K : W → W → ℝ} (hk : PairLaw K) {H J : ℝ}
    (hr : ∀ U, K ∅ U = size U * H) (hj : ∀ U, K U U = size U * J)
    {h c : W → ℝ} (hl : ∀ U, h U = size U * H)
    (hc : Conditional (fun B A => K A B) c) :
    channelValue h c = some ((2 * H - J : ℝ) : EReal) := by
  rw [funext hl, bernoulli_conditional hk hr hj hc]
  simp [channelValue, bernoulli_f, ← EReal.coe_sub]
  ring

theorem bernoulli_normalize (H J : ℝ) :
    normalizeCenter (some ((2 * H - J : ℝ) : EReal)) (some (J : EReal)) =
      some (H : EReal) := by
  rw [normalize_finite, show (2 * H - J + J) / 2 = H by ring]

end Entropy
