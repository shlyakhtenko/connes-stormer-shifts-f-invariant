import Entropy.Matrix.LineConditional
namespace Entropy
open FreeGroup Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1200000
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (hs : ∀ a b, p.form a b = p.form b a)
  {I J : D → Type}
  [∀ A, Fintype (I A)] [∀ A, DecidableEq (I A)] [∀ A, Nonempty (I A)] [Subsingleton (I ∅)]
  [∀ B, Fintype (J B)] [∀ B, DecidableEq (J B)] [∀ B, Nonempty (J B)] [Subsingleton (J ∅)]
  (u : ChannelFamily M I) (v : ChannelFamily M J)

def lineEntropy (A : D) := matrixSiteEntropy p (u.ch A)
def lineTests (A : D) := sInf (matrixTestValues p (u.ch A))

omit [Subsingleton (I ∅)] in
theorem line_entropy_lower : lineLower (lineEntropy p u) := by
  refine ⟨0,fun n => ?_⟩
  rw [mul_zero]
  exact spectral_nonneg (weights_nonneg _) (weights_sum _)

include hs in
theorem line_family_limits (hi : ∀ g U, twoSiteEntropy p u v (U.map (simultaneous g).toEmbedding) =
    twoSiteEntropy p u v U) :
    let K := pairEval (twoSiteEntropy p u v)
    let a := lineEntropy p u
    let b := lineEntropy p v
    (∀ A, K A ∅ = a A) ∧ (∀ B, K ∅ B = b B) ∧
    ∃ c : D → ℝ, Conditional (fun B A => K A B) c ∧ lineLower c ∧
      (∀ A, lineTests p u A ≤ c A) ∧ (∀ A, -a A ≤ lineTests p u A) := by
  intro K a b
  have h := pair_law (twoSite_submodular p u v) hi
  have ha : ∀ A, K A ∅ = a A := twoSite_first p u v
  have hb : ∀ B, K ∅ B = b B := twoSite_second p u v hs
  have hz : K ∅ ∅ = 0 := (ha _).trans (line_empty_entropy p _)
  have hl (A B) : lineTests p u A ≤ K A B - K ∅ B := by
    rw [hb]
    have e := (line_test_bounds p (u.ch A) (v.ch B)).2
    rw [joint_conditional_difference p hs,← twoSite_eval p u v] at e
    exact e
  have hn (A) : -a A ≤ lineTests p u A := (line_test_bounds p (u.ch A) (u.ch A)).1
  obtain ⟨c,hc,hb',he⟩ := line_conditional_limit h hz (fun A B => by
    change -K A ∅ ≤ _
    rw [ha]
    exact (hn A).trans (hl A B))
  refine ⟨ha,hb,c,hc,hb',?_,hn⟩
  intro A
  rw [he]
  exact le_ciInf (hl A)

theorem line_lower_of_neg {a d : D → ℝ} (hs' : Submodular a)
    (hi : ∀ g U, a (leftSet g U) = a U) (hz : a ∅ = 0)
    (h : ∀ A, -a A ≤ d A) : lineLower d := by
  refine ⟨-a {1},fun n => ?_⟩
  rw [mul_neg]
  exact (neg_le_neg (line_subadditive hs' hi hz n)).trans (h _)
end
end Entropy
