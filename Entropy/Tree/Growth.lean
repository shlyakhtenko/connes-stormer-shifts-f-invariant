import Entropy.Tree.Finite
import Entropy.Tree.Exchange

/-! The vanishing argument needs just the intersection identity and the ball growth bound. -/
namespace Entropy
open Filter Topology Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype ι] (s : ι → Equiv.Perm α)

/-- Convert the number of internal edges to the second identity in (2.1). -/
theorem F_size_eq_one {A : Finset α}
    (edges : (∑ i, size (A ∩ A.map (s i).toEmbedding)) = size A - 1) :
    F s size A = 1 := by
  have pair (i : ι) : size (expand s i A) + size (A ∩ A.map (s i).toEmbedding) =
      size A + size A := by
    unfold size expand
    exact_mod_cast (card_union_add_card_inter A (A.map (s i).toEmbedding)).trans
      (by rw [card_map])
  have h := sum_congr (s₁ := univ) rfl (fun i _ => pair i)
  rw [sum_add_distrib, edges, sum_const, card_univ, nsmul_eq_mul] at h
  unfold F
  linarith

/-- The adjacent-radius inequality used in Lemma 2.3. -/
theorem F_pair_le {a : Finset α → ℝ} (ha : Submodular a)
    (hinv : ∀ i U, a (U.map (s i).toEmbedding) = a U) {A B : Finset α}
    (hint : ∀ i, B ∩ B.map (s i).toEmbedding = expand s i A) :
    F s a B + F s a A ≤ a B - (2 * (Fintype.card ι : ℝ) - 1) * a A := by
  have step (i : ι) : a (expand s i B) + a (expand s i A) ≤ a B + a B := by
    have h := ha B (B.map (s i).toEmbedding)
    rw [hint, hinv] at h
    exact h
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  unfold F
  linarith

/-- The abstract form of Corollary 2.4. The geometric assumptions are explicit. -/
theorem vanishing {a : Finset α → ℝ} (ha : Submodular a) (hzero : a ∅ = 0)
    (hn : ∀ U, 0 ≤ a U) (hinv : ∀ i U, a (U.map (s i).toEmbedding) = a U)
    {e : α} (hsing : ∀ x, a {x} = a {e}) (B : ℕ → Finset α) (hB : B 0 = {e})
    (hint : ∀ n i, B (n + 1) ∩ (B (n + 1)).map (s i).toEmbedding = expand s i (B n))
    {κ : ℝ} (hk : κ = 2 * (Fintype.card ι : ℝ) - 1) (hp : 0 < κ)
    (hsmall : Tendsto (fun n => a (B n) / κ ^ n) atTop (𝓝 0))
    (hf : 0 ≤ infValue (fun n => F s a (B n))) : ∀ U, a U = 0 := by
  have hF (n : ℕ) : 0 ≤ F s a (B n) := by
    exact EReal.coe_le_coe_iff.mp (hf.trans (iInf_le (fun m => (F s a (B m) : EReal)) n))
  have growth (n : ℕ) : κ ^ n * a {e} ≤ a (B n) := by
    induction n with
    | zero => simp [hB]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left ih hp.le).trans ?_
      have h := F_pair_le s ha hinv (hint n)
      rw [← hk] at h
      linarith [hF n, hF (n+1)]
  have he : a {e} ≤ 0 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hsmall
    intro n
    exact (le_div_iff₀ (pow_pos hp n)).mpr (by rw [mul_comm]; exact growth n)
  intro U
  induction U using Finset.induction_on with
  | empty => exact hzero
  | @insert x U hx ih =>
    have h := ha {x} U
    rw [singleton_union, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hx),
      hzero, ih, hsing] at h
    exact le_antisymm (by linarith) (hn _)

/-- The last counting step of Theorem 5.4, also used with averaged entropies in 7.1.
The two charges are the masses of the disjoint regions for each letter and its inverse. -/
theorem F_nonneg_of_cover {j : Finset α → ℝ} {A : Finset α} (p q : ι → ℝ)
    (budget : ∑ i, (p i + q i) ≤ j A)
    (bound : ∀ i, (j A - p i) + (j A - q i) ≤ j (expand s i A)) :
    0 ≤ F s j A := by
  have h := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul] at h
  rw [sum_add_distrib] at budget
  unfold F
  linarith

end
end Entropy
