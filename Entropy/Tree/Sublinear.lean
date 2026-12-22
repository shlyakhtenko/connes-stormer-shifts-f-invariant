import Entropy.Tree.Sphere

namespace Entropy
open FreeGroup Finset Filter Topology
noncomputable section

/-- A negative initial drift would persist after adding a small multiple of volume. -/
theorem drift_bound {u s : ℕ → ℝ} {k C : ℝ} (hk : 1 ≤ k)
    (hs : ∀ m, 0 < s m) (ht : Tendsto s atTop atTop)
    (hv : ∀ m, s (m+1) = k * s m + 2)
    (hu : Tendsto (fun m => u m / s m) atTop (𝓝 0))
    (n : ℕ) (h : ∀ m ≥ n, u (m+1) ≤ k * u m + 2 * C) :
    0 ≤ (k - 1) * u n + 2 * C := by
  by_contra! hn
  let ε := -((k - 1) * u n + 2 * C) / ((k - 1) * s n + 2)
  have hp : 0 < (k - 1) * s n + 2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hk) (hs n).le]
  have he : 0 < ε := div_pos (neg_pos.mpr hn) hp
  have heq : ε * ((k - 1) * s n + 2) = -((k - 1) * u n + 2 * C) :=
    div_mul_cancel₀ _ hp.ne'
  have hb (m : ℕ) (hm : n ≤ m) : u m + ε * s m ≤ u n + ε * s n := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      rw [hv]
      linarith [h m hm,mul_le_mul_of_nonneg_left ih (show 0 ≤ k by linarith)]
  have hz : Tendsto (fun m => (u n + ε * s n) / s m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have : 0 + ε ≤ 0 := by
    apply le_of_tendsto_of_tendsto (hu.add (tendsto_const_nhds (x := ε))) hz
    filter_upwards [eventually_ge_atTop n] with m hm
    have he' : (u m + ε * s m) / s m = u m / s m + ε := by
      rw [add_div,mul_div_cancel_right₀ _ (hs m).ne']
    rw [← he']
    exact div_le_div_of_nonneg_right (hb m hm) (hs m).le
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ball_volume (n : ℕ) :
    size (ball ι (n+1)) = (2 * (Fintype.card ι : ℝ) - 1) * size (ball ι n) + 2 := by
  have hs : Submodular (size (α := FreeGroup ι)) := by
    intro A B
    unfold size
    exact le_of_eq (by exact_mod_cast card_union_add_card_inter A B)
  have h := ball_squeeze hs (by simp [size]) n
  rw [rooted_size (ball_rooted _),rooted_size (ball_rooted _)] at h
  linarith [h.1,h.2]

theorem volume_top (hr : 1 ≤ (Fintype.card ι : ℝ)) :
    Tendsto (fun n => size (ball ι n)) atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [ball_volume,Nat.cast_succ]
    have hp : 0 ≤ size (ball ι n) := (Nat.cast_nonneg n).trans ih
    linarith [mul_nonneg (sub_nonneg.mpr hr) hp]

variable {a : Finset (FreeGroup ι) → ℝ}

theorem compare_limit (hr : 1 ≤ (Fintype.card ι : ℝ)) (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U)
    (hu : Tendsto (fun n => a (ball ι n) / size (ball ι n)) atTop (𝓝 0)) (n : ℕ) :
    f a ≤ (((1 - (Fintype.card ι : ℝ)) * a (ball ι n) : ℝ) : EReal) ∧
    (1 - (Fintype.card ι : ℝ)) * a (ball ι n) ≤ F shift a (ball ι n) := by
  let k := 2 * (Fintype.card ι : ℝ) - 1
  have hk : 1 ≤ k := by unfold k; linarith
  have hs (m : ℕ) : 0 < size (ball ι m) := by
    unfold size
    exact_mod_cast (card_pos.mpr ⟨1, (ball_rooted (ι := ι) m).1⟩)
  constructor
  · by_contra! ht
    obtain ⟨c,hc,h⟩ := EReal.exists_between_coe_real ht
    have hu' : Tendsto (fun m => -a (ball ι m) / size (ball ι m)) atTop (𝓝 0) := by
      simpa only [neg_div,neg_zero] using hu.neg
    have he := drift_bound (u := fun m => -a (ball ι m)) hk hs (volume_top hr)
      ball_volume hu' n (C := -c) (by
        intro m _
        have hh : c ≤ F shift a (ball ι (m+1)) :=
          EReal.coe_le_coe_iff.mp (h.le.trans (iInf_le
            (fun A : {A : Finset (FreeGroup ι) // Rooted A} => (F shift a A.val : EReal))
            ⟨_,ball_rooted (m+1)⟩))
        dsimp [k]
        linarith [(ball_squeeze ha hi m).1])
    dsimp [k] at he
    linarith [EReal.coe_lt_coe_iff.mp hc]
  · have he := drift_bound (u := fun m => a (ball ι m)) hk hs (volume_top hr) ball_volume hu n
      (C := F shift a (ball ι n)) (by
        intro m hm
        have hh : F shift a (ball ι m) ≤ F shift a (ball ι n) := ball_antitone ha hi hm
        dsimp [k]
        linarith [(ball_squeeze ha hi m).2])
    dsimp [k] at he
    linarith

theorem scale_limit {v : ℕ → EReal} {z : EReal} (h : Tendsto v atTop (𝓝 z))
    (c : ℝ) (hc : c ≠ 0) : Tendsto (fun n => (c : EReal) * v n) atTop (𝓝 ((c : EReal) * z)) :=
  (EReal.continuousAt_mul (p := ((c : EReal),z)) (.inl (EReal.coe_ne_zero.mpr hc))
    (.inl (EReal.coe_ne_zero.mpr hc)) (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).tendsto.comp (tendsto_const_nhds.prodMk_nhds h)

/-- Lemma 2.3. The comparison with volume applies to either sign of the set function. -/
theorem sublinear_balls (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U) :
    (∀ n, let δ := (a (ball ι (n+1)) - (2 * (Fintype.card ι : ℝ) - 1) * a (ball ι n)) / 2
          F shift a (ball ι (n+1)) ≤ δ ∧ δ ≤ F shift a (ball ι n)) ∧
    (Tendsto (fun n => a (ball ι n) / size (ball ι n)) atTop (𝓝 0) →
      (Fintype.card ι = 1 → f a = 0) ∧
      (1 < Fintype.card ι → ∃ l : EReal, l ≠ ⊥ ∧
        Tendsto (fun n => (a (ball ι n) : EReal)) atTop (𝓝 l) ∧
        f a = ((1 - (Fintype.card ι : ℝ) : ℝ) : EReal) * l)) := by
  refine ⟨ball_squeeze ha hi, fun hu => ?_⟩
  let c := 1 - (Fintype.card ι : ℝ)
  have hlim (hr : 1 ≤ (Fintype.card ι : ℝ)) :
      Tendsto (fun n => ((c * a (ball ι n) : ℝ) : EReal)) atTop (𝓝 (f a)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ball_limit ha hi)
      (fun n => (compare_limit hr ha hi hu n).1)
      (fun n => EReal.coe_le_coe_iff.mpr (compare_limit hr ha hi hu n).2)
  constructor
  · intro hr
    have h := hlim (by simp [hr])
    exact tendsto_nhds_unique h (by simp [c,hr])
  · intro hr
    have hr' : 1 < (Fintype.card ι : ℝ) := by exact_mod_cast hr
    have hc : c < 0 := sub_neg.mpr hr'
    let l := ((c⁻¹ : ℝ) : EReal) * f a
    have hl : Tendsto (fun n => (a (ball ι n) : EReal)) atTop (𝓝 l) := by
      apply (scale_limit (hlim hr'.le) c⁻¹ (inv_ne_zero hc.ne)).congr'
      refine Eventually.of_forall fun n => ?_
      dsimp only
      rw [← EReal.coe_mul,inv_mul_cancel_left₀ hc.ne]
    have he : f a = (c : EReal) * l := by
      apply tendsto_nhds_unique (hlim hr'.le)
      simpa only [EReal.coe_mul] using scale_limit hl c hc.ne
    refine ⟨l,?_,hl,he⟩
    intro hb
    rw [hb,EReal.mul_bot_of_neg (by exact_mod_cast hc)] at he
    rw [f_ball ha hi] at he
    exact infValue_ne_top _ he

end
end Entropy
