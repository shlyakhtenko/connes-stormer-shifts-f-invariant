import Entropy.Matrix.LineExchange
import Entropy.Matrix.StateChannels
namespace Entropy
open FreeGroup Finset Filter Topology
noncomputable section
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ

theorem line_subadditive {a : D → ℝ} (hs : Submodular a)
    (hi : ∀ g U, a (leftSet g U) = a U) (h₀ : a ∅ = 0) (n : ℕ) :
    a (lineBlock n) ≤ n * a {1} := by
  induction n with
  | zero => simpa [lineBlock] using h₀.le
  | succ n ih =>
    have h := line_increments a hs hi (Nat.zero_le n)
    have e : lineBlock 1 = {1} := by simp [lineBlock]
    have e' : lineBlock 0 = ∅ := by simp [lineBlock]
    dsimp only at h
    rw [zero_add,e,e',h₀] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

theorem line_conditional_limit {K : D → D → ℝ} (h : PairLaw K) (hz : K ∅ ∅ = 0)
    (hl : ∀ A B, -K A ∅ ≤ K A B - K ∅ B) :
    ∃ c : D → ℝ, Conditional (fun B A => K A B) c ∧ lineLower c ∧
      ∀ A, c A = ⨅ B, K A B - K ∅ B := by
  let c := fun A => ⨅ B, K A B - K ∅ B
  have he (A B) : -K A ∅ ≤ K A B - K ∅ B := hl A B
  have hb (A) : BddBelow (Set.range (fun B => K A B - K ∅ B)) :=
    ⟨-K A ∅,by rintro _ ⟨B,rfl⟩; exact he A B⟩
  refine ⟨c,?_,⟨-K {1} ∅,?_⟩,fun _ => rfl⟩
  · intro A
    apply tendsto_atTop_ciInf _ (hb A)
    intro B E hbe
    have p := h.sub A B ∅ E
    rw [union_empty,inter_empty,union_eq_right.mpr hbe,inter_eq_left.mpr hbe] at p
    dsimp only
    linarith
  intro n
  rw [mul_neg]
  exact (neg_le_neg (line_subadditive h.first.1 h.first.2 hz n)).trans
    (le_ciInf (he (lineBlock n)))

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H)
  {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
  (u : Channel (fullMatrix I) M) (v : Channel (fullMatrix J) M)

theorem line_test_bounds :
    -matrixSiteEntropy p u ≤ sInf (matrixTestValues p u) ∧
      sInf (matrixTestValues p u) ≤ conditionalEntropy (jointDensity p u v) := by
  have h : -matrixSiteEntropy p u ∈ lowerBounds (matrixTestValues p u) := by
    rintro _ ⟨γ,fg,dg,ng,w,rfl⟩
    have e := (conditional_bounds (jointDensity p u w)).1
    rw [pairing_fixed_left p u w u] at e
    exact e
  have hm : conditionalEntropy (jointDensity p u v) ∈ matrixTestValues p u :=
    ⟨J,_,_,_,v,rfl⟩
  exact ⟨le_csInf ⟨_,hm⟩ h,csInf_le ⟨_,h⟩ hm⟩

theorem line_empty_entropy [Subsingleton I] : matrixSiteEntropy p u = 0 := by
  let ρ := marginalA (jointDensity p u u)
  let i := Classical.arbitrary I
  have he : weights ρ i = 1 := by
    simpa only [show (univ : Finset I) = {i} by ext x; simp [Subsingleton.elim x i],sum_singleton]
      using weights_sum ρ
  change spectralSum (weights ρ) = 0
  unfold spectralSum
  rw [show (univ : Finset I) = {i} by ext x; simp [Subsingleton.elim x i],sum_singleton,he]
  simp
end
end Entropy
