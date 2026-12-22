import Entropy.Tree.Minimum

namespace Entropy
open FreeGroup
noncomputable section
variable {ι : Type*} [DecidableEq ι] [LinearOrder (ι × Bool)] {b : FBasis ι}

inductive Rise (b : FBasis ι) : FreeGroup ι → Prop
  | start : Rise b 1
  | step {p x} : Rise b x → Signed b p → earlier x (p * x) → Rise b (p * x)

theorem compare_words (x y : FreeGroup ι) : x = y ∨ earlier x y ∨ earlier y x := by
  rcases lt_trichotomy (norm x) (norm y) with h | h | h
  · exact .inr (.inl (.inl h))
  · rcases lt_trichotomy x.toWord y.toWord with e | e | e
    · exact .inr (.inl (.inr ⟨h,e⟩))
    · exact .inl (toWord_injective e)
    · exact .inr (.inr (.inr ⟨h.symm,e⟩))
  · exact .inr (.inr (.inl h))

theorem earlier_ne {x y : FreeGroup ι} (h : earlier x y) : x ≠ y := by
  rintro rfl
  simp [earlier] at h

theorem earlier_le {x y : FreeGroup ι} (h : earlier x y) : norm x ≤ norm y :=
  h.elim (fun e => e.le) (fun e => e.1.le)

variable [Fintype ι]

theorem rise_closed (hb : Best b) {x p : FreeGroup ι} (hx : Rise b x) (hp : Signed b p) :
    Rise b (p * x) := by
  rcases compare_words x (p * x) with e | h | h
  · rwa [← e]
  · exact .step hx hp h
  cases hx with
  | start =>
    have e := earlier_le h
    rw [norm_one, Nat.le_zero, norm_eq_zero] at e
    exact (earlier_ne h e).elim
  | @step q z hz hq he =>
    have eq : p⁻¹ = q := unique_descent hb (signed_inv hp) hq
      (y := q * z) (by rw [inv_inv]; exact h) (by rw [inv_mul_cancel_left]; exact he)
    rwa [← eq, mul_inv_cancel_left]

theorem rise_all (hb : Best b) (x : FreeGroup ι) : Rise b x := by
  have h (g : FreeGroup ι) : ∀ z, Rise b z → Rise b (b g * z) := by
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of i => exact fun _ hz => rise_closed hb hz ⟨i,.inl rfl⟩
    | inv_of i _ =>
      intro z hz
      rw [_root_.map_inv]
      exact rise_closed hb hz (signed_inv ⟨i,.inl rfl⟩)
    | mul g f hg hf =>
      intro z hz
      rw [_root_.map_mul,mul_assoc]
      exact hg _ (hf _ hz)
  simpa using h (b.symm x) 1 .start

theorem short_rise (hb : Best b) {x : FreeGroup ι} (hx : Rise b x) (hl : norm x ≤ 1) :
    x = 1 ∨ Signed b x := by
  induction hx with
  | start => exact .inl rfl
  | @step p z hz hp h ih =>
    have hle := (earlier_le h).trans hl
    rcases ih hle with e | hs
    · rw [e,mul_one]; exact .inr hp
    by_cases e : z = 1
    · rw [e,mul_one]; exact .inr hp
    have hn : norm z ≠ 0 := fun k => e (norm_eq_zero.mp k)
    have hne : p⁻¹ ≠ z := by
      intro he
      rw [← he,mul_inv_cancel] at h
      have := earlier_le h
      rw [norm_inv_eq,norm_one] at this
      rw [← he,norm_inv_eq] at hn
      omega
    have hi : p⁻¹ ≠ z⁻¹ := by
      intro he
      have he' := inv_injective he
      subst p
      obtain ⟨k,hk⟩ := (show Red (z.toWord ++ z.toWord) (z * z).toWord by
        rw [toWord_mul]; exact reduce.red).length
      rw [List.length_append] at hk
      have := earlier_le h
      unfold FreeGroup.norm at *
      omega
    have ht := stable_signed hb (signed_inv hp) hs hne hi
    rw [inv_inv] at ht
    have hnp : norm p ≤ norm (p * z) := by
      rw [← norm_inv_eq (x := p)] -- compare with the signed input
      exact le_of_not_gt (fun he => ht (.inl (by simpa using he)))
    obtain ⟨k,hk⟩ := (show Red (p.toWord ++ z.toWord) (p * z).toWord by
      rw [toWord_mul]; exact reduce.red).length
    rw [List.length_append] at hk
    have hpos : norm p ≠ 0 := by
      intro he
      rw [norm_eq_zero] at he
      rw [he, one_mul] at h
      exact earlier_ne h rfl
    have := earlier_le h
    unfold FreeGroup.norm at *
    omega

theorem signed_standard (hb : Best b) (i : ι) : Signed b (of i) :=
  (short_rise hb (rise_all hb _) (norm_of i).le).resolve_left (of_ne_one i)

end
end Entropy
