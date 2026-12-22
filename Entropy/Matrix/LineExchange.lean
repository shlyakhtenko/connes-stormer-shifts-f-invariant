import Entropy.Matrix.LineRate
namespace Entropy
open FreeGroup Finset Filter Topology
noncomputable section
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ

theorem line_slope_bound (u : ℕ → ℝ) (hm : Antitone (fun n => u (n+1) - u n))
    (C : ℝ) (hc : ∀ n, n*C ≤ u n) : ∀ n, C ≤ u (n+1) - u n := by
  intro n
  by_contra! hn
  let d := u (n+1) - u n
  have h (k : ℕ) : u (n+k) ≤ u n + k*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : u (n+k+1) - u (n+k) ≤ d := hm (Nat.le_add_right n k)
      rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((u n - n*C)/(C-d))
  have he := (div_lt_iff₀ (show 0 < C-d from sub_pos.mpr hn)).mp hk
  have ha := (hc (n+k)).trans (h k)
  rw [Nat.cast_add] at ha
  linarith

def lineLower (a : D → ℝ) := ∃ C : ℝ, ∀ n : ℕ, n*C ≤ a (lineBlock n)

theorem line_limit {a : D → ℝ} (hs : Submodular a)
    (hi : ∀ g U, a (leftSet g U) = a U) (h₀ : a ∅ = 0) (hb : lineLower a) :
    f a = ((f a).toReal : EReal) ∧
    Tendsto (fun n : ℕ => a (lineBlock n) / n) atTop (𝓝 (f a).toReal) ∧
    (f a).toReal ≤ a {1} := by
  obtain ⟨C,hc⟩ := hb
  have h := line_slope_bound (fun n => a (lineBlock n)) (line_increments a hs hi) C hc
  obtain ⟨r,hr,ht⟩ := line_rate a hs hi h₀ ⟨C,by rintro _ ⟨n,rfl⟩; exact h n⟩
  rw [hr,EReal.toReal_coe]
  refine ⟨rfl,ht,?_⟩
  have e := f_le_singleton hs (fun i => hi (of i)) h₀
  rw [hr] at e
  exact EReal.coe_le_coe_iff.mp e
theorem line_exchange {L : Finset (Γ ⊕ Γ) → ℝ} {c d : D → ℝ}
    (hl : Submodular L) (hi : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U)
    (hz : L ∅ = 0)
    (hc : Conditional (fun B A => pairEval L A B) c) (hd : Conditional (pairEval L) d)
    (hA : lineLower (fun A => pairEval L A ∅)) (hB : lineLower (fun B => pairEval L ∅ B))
    (hC : lineLower c) (hD : lineLower d) :
    let a := fun A => pairEval L A ∅
    let b := fun B => pairEval L ∅ B
    let r := (f a).toReal - (f c).toReal
    (f b).toReal - d {1} ≤ r ∧ (f b).toReal - (f d).toReal = r ∧
      Tendsto (fun n : ℕ => (b (lineBlock n) - d (lineBlock n)) / n) atTop (𝓝 r) := by
  intro a b r
  have h := pair_law hl hi
  have h₀ : pairEval L ∅ ∅ = 0 := by simpa [pairEval] using hz
  obtain ⟨⟨cz,cs,ci⟩,⟨dz,ds,di⟩,_,_,e,e'⟩ := exchange_exhaustions hl hi hc hd
  obtain ⟨ea,_,_⟩ := line_limit h.first.1 h.first.2 h₀ hA
  obtain ⟨eb,tb,_⟩ := line_limit h.swap.first.1 h.swap.first.2 h₀ hB
  obtain ⟨ec,_,_⟩ := line_limit cs ci cz hC
  obtain ⟨ed,td,hd'⟩ := line_limit ds di dz hD
  have eq : (f b).toReal - (f d).toReal = r := by
    have ee : f a + f d = f b + f c := e.symm.trans e'
    rw [show f a = _ from ea,ed,show f b = _ from eb,ec,← EReal.coe_add,← EReal.coe_add] at ee
    exact sub_eq_sub_iff_add_eq_add.mpr (EReal.coe_eq_coe_iff.mp ee).symm
  refine ⟨(sub_le_sub_left hd' _).trans_eq eq,eq,?_⟩
  rw [← eq]
  exact (tb.sub td).congr fun n => (sub_div _ _ _).symm
end
end Entropy
