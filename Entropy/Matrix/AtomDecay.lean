import Entropy.Matrix.ProductEigenvalues

namespace Entropy
open Finset Filter
open scoped Topology
noncomputable section
variable {I : Type} [Fintype I] (q : I → ℝ) (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1)
  (p : ℕ → ℝ → ℝ) (hrec : ∀ n x, p (n+1) x = ∑ i, q i * p n (x / q i))

include hq ht hrec in
theorem atom_predecessor (n : ℕ) (B : ℝ) (hb : ∀ y, p n y ≤ B) (x : ℝ) (i : I) :
    q i * (B - p n (x / q i)) ≤ B - p (n+1) x := by
  calc
    _ ≤ ∑ j, q j * (B - p n (x / q j)) :=
      single_le_sum (f := fun j => q j * (B - p n (x / q j)))
        (fun j _ => mul_nonneg (hq j).le (sub_nonneg.mpr (hb _))) (mem_univ i)
    _ = _ := by simp_rw [mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul,hrec]

include hq ht hrec in
theorem atom_paths (i j : I) (n : ℕ) (B : ℝ) (hb : ∀ m, n ≤ m → ∀ y, p m y ≤ B)
    (k : ℕ) (x : ℝ) (r : ℕ) (hr : r ≤ k) :
    (min (q i) (q j))^k * (B - p n (x / q j ^ k * (q j / q i)^r)) ≤
      B - p (n+k) x := by
  induction k generalizing x r with
  | zero => simp [Nat.eq_zero_of_le_zero hr]
  | succ k ih =>
    have step (s : I) (hs : min (q i) (q j) ≤ q s) (t : ℕ) (h : t ≤ k) :
        min (q i) (q j) ^ (k+1) *
          (B - p n (x / q s / q j ^ k * (q j / q i)^t)) ≤ B - p (n+k+1) x := by
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih _ _ h) (le_min (hq i).le (hq j).le)).trans
        ((mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hb _ (Nat.le_add_right n k) _))).trans
          (atom_predecessor q hq ht p hrec _ B (hb _ (Nat.le_add_right n k)) x s))
    cases r with
    | zero => simpa only [pow_succ',div_div_eq_mul_div,div_eq_mul_inv,mul_inv_rev, mul_assoc,mul_comm,mul_left_comm] using step j (min_le_right _ _) 0 (Nat.zero_le k)
    | succ r =>
      have e : x / q i / q j ^ k * (q j / q i)^r =
          x / q j ^ (k+1) * (q j / q i)^(r+1) := by
        rw [pow_succ,pow_succ]
        have hi := hq i
        have hj := hq j
        field_simp
      rw [← e]
      exact step i (min_le_left _ _) r (Nat.le_of_succ_le_succ hr)

include hq ht hrec in
theorem atom_decay (i j : I) (hij : q i < q j)
    (hs : ∀ n (s : Finset ℝ), ∑ x ∈ s, p n x ≤ 1)
    (hz : ∀ n, p n 0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, p n x < ε := by
  let S := {B : ℝ | ∃ n : ℕ, ∀ m, n ≤ m → ∀ x, p m x ≤ B}
  have hne : S.Nonempty := ⟨1,0,fun m _ x => by simpa using hs m {x}⟩
  have hl : BddBelow S := by
    refine ⟨0,?_⟩
    rintro B ⟨n,h⟩
    simpa [hz] using h n le_rfl 0
  let L := sInf S
  have hL : L < ε := by
    by_contra! h
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / (ε / 2))
    have hk' : 1 < (↑(k+1 : ℕ) : ℝ) * (ε / 2) := by
      push_cast
      linarith [(div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hk]
    let c := min (q i) (q j) ^ k
    have hpos : 0 < c := pow_pos (lt_min (hq i) (hq j)) _
    have hd : 0 < c * (ε / 2) := by positivity
    obtain ⟨B,⟨n,hb⟩,hB⟩ := exists_lt_of_csInf_lt hne (show L < L + c * (ε / 2) by linarith)
    have hLB : L ≤ B := csInf_le hl ⟨n,hb⟩
    have hnew : B - c * (ε / 2) ∈ S := by
      refine ⟨n+k,?_⟩
      intro m hm x
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_right_comm]
      by_contra! hx
      have hx0 : x ≠ 0 := by
        intro he
        rw [he,hz] at hx
        have hc : c ≤ 1 := pow_le_one₀ (lt_min (hq i) (hq j)).le
          ((min_le_left _ _).trans (ht ▸ single_le_sum (f := q) (fun t _ => (hq t).le) (mem_univ i)))
        nlinarith
      let f := fun r : ℕ => x / q j ^ k * (q j / q i)^r
      have hinj : Function.Injective f := by
        intro a b hab
        exact (pow_right_strictMono₀ ((one_lt_div (hq i)).mpr hij)).injective
          (mul_left_cancel₀ (div_ne_zero hx0 (pow_ne_zero _ (hq j).ne')) hab)
      have hsum := hs (n+t) ((range (k+1)).image f)
      rw [sum_image hinj.injOn] at hsum
      apply hk'.not_ge
      calc
        _ = ∑ _r ∈ range (k+1), ε / 2 := by simp
        _ ≤ ∑ r ∈ range (k+1), p (n+t) (f r) := by
          apply sum_le_sum
          intro r hr
          have hv : c * (B - p (n+t) (f r)) ≤ B - p (n+t+k) x :=
            atom_paths q hq ht p hrec i j (n+t) B
              (fun m hm => hb m (le_trans (Nat.le_add_right _ _) hm)) k x r
              (Nat.le_of_lt_succ (mem_range.mp hr))
          have hw : B - p (n+t) (f r) < ε / 2 := lt_of_mul_lt_mul_left (by linarith) hpos.le
          linarith
        _ ≤ 1 := hsum
    have hlow : L ≤ B - c * (ε / 2) := csInf_le hl hnew
    linarith
  obtain ⟨B,⟨n,hb⟩,hB⟩ := exists_lt_of_csInf_lt hne hL
  exact eventually_atTop.2 ⟨n,fun m hm x => (hb m hm x).trans_lt hB⟩

end
end Entropy
