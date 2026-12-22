import Entropy.Matrix.LineFamily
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

def lineInformation := (f (lineEntropy p u)).toReal - (f (lineTests p u)).toReal

def lineScore := (f (lineEntropy p u)).toReal - lineTests p u {1}

def blockInformation (n : ℕ) :=
  (lineEntropy p u (lineBlock n) - lineTests p u (lineBlock n)) / n

theorem line_tests_lower (ha : Submodular (lineEntropy p u))
    (hi : ∀ g A, lineEntropy p u (leftSet g A) = lineEntropy p u A) :
    lineLower (lineTests p u) :=
  line_lower_of_neg ha hi (line_empty_entropy p (u.ch ∅))
    (fun A => (line_test_bounds p (u.ch A) (u.ch A)).1)

include hs in
theorem line_information_bound
    (hi : ∀ g U, twoSiteEntropy p u v (U.map (simultaneous g).toEmbedding) = twoSiteEntropy p u v U)
    (hd : Conditional (pairEval (twoSiteEntropy p u v)) (lineTests p v))
    (hc₀ : Conditional (fun B A => pairEval (twoSiteEntropy p u u) A B) (lineTests p u))
    (hi₀ : ∀ g U, twoSiteEntropy p u u (U.map (simultaneous g).toEmbedding) = twoSiteEntropy p u u U) :
    lineScore p v ≤ lineInformation p v ∧
    Tendsto (blockInformation p v) atTop (𝓝 (lineInformation p v)) ∧
    lineInformation p v ≤ lineInformation p u := by
  let L := twoSiteEntropy p u v
  have hl := twoSite_submodular p u v
  have h := pair_law hl hi
  obtain ⟨ha,hb,c,hc,hC,hle,_⟩ := line_family_limits p hs u v hi
  have ea : (fun A => pairEval L A ∅) = lineEntropy p u := funext ha
  have eb : (fun B => pairEval L ∅ B) = lineEntropy p v := funext hb
  have hz : L ∅ = 0 := by
    simpa [pairEval,L] using (ha ∅).trans (line_empty_entropy p (u.ch ∅))
  have hA := h.first
  have hB := h.swap.first
  change Submodular (fun A => pairEval L A ∅) ∧ _ at hA
  change Submodular (fun B => pairEval L ∅ B) ∧ _ at hB
  have hu := line_tests_lower p u (ea ▸ hA.1) (by rw [← ea]; exact hA.2)
  have hv := line_tests_lower p v (eb ▸ hB.1) (by rw [← eb]; exact hB.2)
  have hrate := line_exchange hl hi hz hc hd (by rw [ea]; exact line_entropy_lower p u)
    (by rw [eb]; exact line_entropy_lower p v) hC hv
  dsimp only at hrate
  rw [ea,eb] at hrate
  obtain ⟨hs₁,he,ht⟩ := hrate
  refine ⟨hs₁.trans_eq he.symm,?_,?_⟩
  · unfold lineInformation
    rw [he]
    exact ht.congr fun n => congrArg (fun x : ℝ => (x - lineTests p v (lineBlock n)) / n)
      (hb (lineBlock n))
  obtain ⟨cz,cs,ci⟩ := conditional_law h.swap hc
  obtain ⟨uz,us,ui⟩ := conditional_law (pair_law (twoSite_submodular p u u) hi₀).swap hc₀
  have hm := le_of_tendsto_of_tendsto (line_limit us ui uz hu).2.1
    (line_limit cs ci cz hC).2.1 (Eventually.of_forall (fun n =>
      div_le_div_of_nonneg_right (hle (lineBlock n)) (Nat.cast_nonneg n)))
  unfold lineInformation
  rw [he]
  exact sub_le_sub_left hm _
end
end Entropy
