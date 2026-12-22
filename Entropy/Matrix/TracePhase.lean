import Entropy.Matrix.PhaseCoefficient

namespace Entropy
open WithLp ClosedSubmodule Matrix Filter VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder Topology Kronecker
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] vpGroup vpSpace
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [Fintype I] [DecidableEq I] [Nonempty I]
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (B : VonNeumannAlgebra H)
  (z : Matrix I I ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
  (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
  (hs : ∀ a ∈ B, a v = 0 → a = 0)

def tracePhase (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
    (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ B, a v = 0 → a = 0) :=
  columnPhase (traceStandard f v B z hz hc hs)

include hz hc hs in
theorem trace_phase_unitary (t : ℝ) : tracePhase f v B z hz hc hs t ∈ unitary (H →L[ℂ] H) :=
  column_phase_unitary (traceStandard f v B z hz hc hs)
    (fun _ _ => relative_graph_rotate B v (productPositive f v B z)) t

theorem trace_phase_rate {A C : VonNeumannAlgebra H}
    (hf : representsFactor A f) (hv : ‖v‖ = 1) (h : A ≤ C.commutant)
    (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
    (hc : DenseRange (fun a : (A ⊔ C).toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ A ⊔ C, a v = 0 → a = 0) :
    phaseRate v (tracePhase f v (A ⊔ C) z hz hc hs) (siteDivergence f v (A ⊔ C)) := by
  let W := traceStandard f v (A ⊔ C) z hz hc hs
  have hr := phase_rate_of_window_limit W (firstColumn v)
    (trace_absolute_range (A ⊔ C) v f z hz hc hs)
    (trace_standard_limit f v z hf hv h hz hc hs)
  have hg : conjugateGraph W.toClosedSubmodule :=
    fun _ _ => relative_graph_rotate (A ⊔ C) v (productPositive f v (A ⊔ C) z)
  refine Filter.Tendsto.congr (fun t => ?_) hr
  rw [← column_phase_lift W hg, column_inner, column_inner]
  rfl

variable [Fintype J] [DecidableEq J] [Nonempty J] {A N C : VonNeumannAlgebra H}
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem chain_upper_phase_iff (hf : representsFactor A f) (hg : representsFactor N g)
    (hj : representsFactor (A ⊔ N) j) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)
    (hm : A ⊔ N ≤ C.commutant)
    (a : Matrix I I ℂ) (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ i k, (star a * a) i k = siteTrace I (single i k 1))
    (hw : ∀ i k, (star w * w) i k = siteTrace (I × J) (single i k 1))
    (hc : DenseRange (fun b : (A ⊔ N ⊔ C).toStarSubalgebra => b.val v))
    (hs : ∀ b ∈ A ⊔ N ⊔ C, b v = 0 → b = 0) :
    ChainUpper v A N C ↔ ∃ d : ℝ, siteDivergence g v (N ⊔ C) ≤ d ∧
      phaseRate v (phaseQuotient (tracePhase j v (A ⊔ N ⊔ C) w hw hc hs)
        (tracePhase f v (A ⊔ (N ⊔ C)) a ha (by rwa [← sup_assoc]) (by rwa [← sup_assoc]))) d := by
  have h₁ : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hm)))
  have hc' : DenseRange (fun b : (A ⊔ (N ⊔ C)).toStarSubalgebra => b.val v) := by rwa [← sup_assoc]
  have hs' : ∀ b ∈ A ⊔ (N ⊔ C), b v = 0 → b = 0 := by rwa [← sup_assoc]
  have he := phase_rate_quotient v _ _ (trace_phase_unitary j v _ w hw hc hs)
    (trace_phase_unitary f v _ a ha hc' hs') (trace_phase_rate j v w hj hv hm hw hc hs)
    (trace_phase_rate f v a hf hv h₁ ha hc' hs')
  rw [chain_upper_divergence_iff f hf g hg j hj v hv h hm]
  constructor
  · exact fun hh => ⟨_, le_sub_iff_add_le'.mpr hh, he⟩
  · rintro ⟨d,hd,hr⟩
    have := phase_rate_unique hr he
    linarith
end
end Entropy
