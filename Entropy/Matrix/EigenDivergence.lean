import Entropy.Matrix.AtomDecay

namespace Entropy
open Finset Filter Real
noncomputable section
variable {I : Type} [Fintype I] (q : I → ℝ) (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1)

def productAtom (n : ℕ) (x : ℝ) :=
  ∑ w : Fin n → I, if (∏ i, q (w i)) = x then ∏ i, q (w i) else 0

include hq in
theorem product_atom_step (n : ℕ) (x : ℝ) :
    productAtom q (n+1) x = ∑ i, q i * productAtom q n (x / q i) := by
  unfold productAtom
  rw [← (Fin.consEquiv (n := n) (fun _ => I)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Fin.prod_univ_succ]
  have he (a : ℝ) : q i * a = x ↔ a = x / q i := by
    rw [eq_div_iff (hq i).ne',mul_comm]
  simp [Fin.consEquiv,he,mul_ite]

include hq ht in
theorem product_atom_decay (i j : I) (hij : q i < q j) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, productAtom q n x < ε := by
  refine atom_decay q hq ht _ (product_atom_step q hq) i j hij ?_ ?_ ε hε
  · intro n s
    unfold productAtom
    rw [sum_comm]
    have ht' : ∑ w : Fin n → I, ∏ r, q (w r) = 1 := by
      simpa [ht] using (Fintype.prod_sum fun _ : Fin n => q).symm
    refine le_trans ?_ ht'.le
    apply sum_le_sum
    intro w _
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact prod_nonneg (fun _ _ => (hq _).le)
  · intro n
    apply sum_eq_zero
    intro w _
    exact if_neg (prod_pos (fun _ _ => hq _)).ne'

variable {G : Type} [DecidableEq G] (A : Finset G)

theorem eigen_law_atom (x : ↥(productSpectrum q A)) :
    eigenLaw q A x = productAtom q A.card x.val := by
  let e : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  unfold eigenLaw productAtom
  rw [← (e.arrowCongr (Equiv.refl I)).sum_comp]
  apply sum_congr rfl
  intro w _
  have hp : (∏ i, q ((e.arrowCongr (Equiv.refl I)) w i)) = productEigenvalue q A w :=
    e.symm.prod_comp (fun i => q (w i))
  rw [hp]
  simp only [Subtype.ext_iff,eigenLabel]

include hq ht in
theorem eigen_entropy_diverges (i j : I) (hij : q i < q j) (b : ℝ) :
    ∃ N : ℕ, ∀ U : Finset G, N ≤ U.card → b ≤ eigenEntropy q U := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (product_atom_decay q hq ht i j hij _ (exp_pos (-b)))
  refine ⟨N,?_⟩
  intro U hu
  have he : ∑ x, eigenLaw q U x = 1 := by
    unfold eigenLaw
    simp_rw [← sum_filter]
    rw [sum_fiberwise,product_mass_total q U ht]
  calc
    b = ∑ x, eigenLaw q U x * b := by rw [← sum_mul,he,one_mul]
    _ ≤ eigenEntropy q U := by
      apply sum_le_sum
      intro x _
      have hp : 0 ≤ eigenLaw q U x := by
        unfold eigenLaw
        apply sum_nonneg
        intro w _
        split
        · exact prod_nonneg (fun _ _ => (hq _).le)
        · exact le_rfl
      rcases hp.eq_or_lt with h|h
      · simp [← h,negMulLog]
      have hx : eigenLaw q U x < exp (-b) := by rw [eigen_law_atom]; exact hN _ hu _
      have hlog := (log_lt_iff_lt_exp h).mpr hx
      unfold negMulLog
      nlinarith

end
end Entropy
