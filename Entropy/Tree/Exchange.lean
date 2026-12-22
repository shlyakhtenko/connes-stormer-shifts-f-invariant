import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! The limit calculation in Proposition 2.2. Only finite-radius values live in ℝ. -/
namespace Entropy
open Filter Topology
noncomputable section

/-- The infimum may be minus infinity. -/
def infValue (a : ℕ → ℝ) : EReal := ⨅ n, (a n : EReal)

theorem infValue_ne_top (a : ℕ → ℝ) : infValue a ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (iInf_le (fun n => (a n : EReal)) 0) (EReal.coe_lt_top _))

theorem tendsto_infValue {a : ℕ → ℝ} (ha : Antitone a) :
    Tendsto (fun n => (a n : EReal)) atTop (𝓝 (infValue a)) :=
  tendsto_atTop_iInf fun _ _ h => EReal.coe_le_coe_iff.mpr (ha h)

/-- Addition is continuous along two decreasing sequences with finite terms. -/
theorem tendsto_add_infValue {a b : ℕ → ℝ} (ha : Antitone a) (hb : Antitone b) :
    Tendsto (fun n => (a n : EReal) + (b n : EReal)) atTop (𝓝 (infValue a + infValue b)) :=
  (EReal.continuousAt_add (p := (infValue a, infValue b))
    (.inl (infValue_ne_top a)) (.inr (infValue_ne_top b))).tendsto.comp
    ((tendsto_infValue ha).prodMk_nhds (tendsto_infValue hb))

/-- Take a difference before passing to the extended reals. -/
theorem split_infValue {a b : ℕ → ℝ} (ha : Antitone a) (hb : Antitone b) {c : ℝ}
    (hc : Tendsto (fun n => a n - b n) atTop (𝓝 c)) :
    infValue a = infValue b + (c : EReal) := by
  have h := (EReal.continuousAt_add (p := (infValue b, (c : EReal)))
    (.inl (infValue_ne_top b)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    ((tendsto_infValue hb).prodMk_nhds (EReal.tendsto_coe.mpr hc))
  apply tendsto_nhds_unique (tendsto_infValue ha)
  change Tendsto (fun n => (b n : EReal) + ((a n - b n : ℝ) : EReal)) _ _ at h
  simpa only [← EReal.coe_add, add_sub_cancel] using h

theorem diag_infValue {L : ℕ → ℕ → ℝ} (h₁ : ∀ n, Antitone (fun m => L m n))
    (h₂ : ∀ m, Antitone (L m)) :
    infValue (fun n => L n n) = ⨅ n, infValue (fun m => L m n) := by
  unfold infValue
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun m => ?_
    refine (iInf_le (fun k => (L k k : EReal)) (max m n)).trans ?_
    exact EReal.coe_le_coe_iff.mpr
      (((h₁ _ (le_max_left m n))).trans (h₂ m (le_max_right m n)))
  · refine le_iInf fun n => ?_
    exact (iInf_le (fun k => ⨅ m, (L m k : EReal)) n).trans
      (iInf_le (fun m => (L m n : EReal)) n)

/-- One exhaustion order. Apply also to the transpose for the other order. -/
theorem exchange {L : ℕ → ℕ → ℝ} {a d : ℕ → ℝ}
    (h₁ : ∀ n, Antitone (fun m => L m n)) (h₂ : ∀ m, Antitone (L m))
    (ha : Antitone a) (hd : Antitone d)
    (hlim : ∀ n, Tendsto (fun m => L m n - a m) atTop (𝓝 (d n))) :
    infValue (fun n => L n n) = infValue a + infValue d := by
  have rows : Antitone (fun n => infValue (fun m => L m n)) := by
    intro i j hij
    exact iInf_mono fun m => EReal.coe_le_coe_iff.mpr (h₂ m hij)
  rw [diag_infValue h₁ h₂]
  apply tendsto_nhds_unique (tendsto_atTop_iInf rows)
  have h := (tendsto_const_nhds (x := infValue a) (f := atTop (α := ℕ))).prodMk_nhds
    (tendsto_infValue hd)
  have h' := (EReal.continuousAt_add (p := (infValue a, infValue d))
    (.inl (infValue_ne_top a)) (.inr (infValue_ne_top d))).tendsto.comp h
  exact h'.congr' (Eventually.of_forall fun n => (split_infValue (h₁ n) ha (hlim n)).symm)

/-- The domain restriction in Theorem 3.3 excludes the indeterminate difference. -/
theorem difference_eq {a b c d : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (h₁ : a ≠ ⊥ ∨ b ≠ ⊥) (h₂ : c ≠ ⊥ ∨ d ≠ ⊥)
    (h : a + d = c + b) : a - b = c - d := by
  induction a <;> induction b <;> induction c <;> induction d <;>
    simp_all [← EReal.coe_add, ← EReal.coe_sub]
  linarith

end
end Entropy
