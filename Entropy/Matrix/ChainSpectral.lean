import Entropy.Matrix.NestedTrace

namespace Entropy
open ClosedSubmodule Filter Matrix VonNeumannAlgebra MeasureTheory
open scoped Kronecker InnerProductSpace ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
  {A N C : VonNeumannAlgebra H}
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor A f)
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor N g)
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
  (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)


def traceLogSequence (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)
    (B : VonNeumannAlgebra H) (z : Matrix I I ℂ) (n : ℕ) :=
  ⟪v,modularLogApprox B v (productPositive f v B z) n v⟫_ℝ

include hf hv in
theorem trace_log_converges (hc' : A ≤ C.commutant) (z : Matrix I I ℂ)
    (hz : ∀ X, ∀ y ∈ C, productForm f v z (f X*y) = siteTrace I X * vecForm v y) :
    Tendsto (traceLogSequence f v (A ⊔ C) z) atTop (𝓝 (siteDivergence f v (A ⊔ C))) := by
  obtain ⟨hi,he⟩ := modular_trace_value f hf v hv hc' z hz
  unfold traceConditional at he
  have hd : modularLogIntegral (A ⊔ C) v (productPositive f v (A ⊔ C) z) =
      siteDivergence f v (A ⊔ C) := by linarith
  rw [← hd]
  exact spectral_log_limit _ v _ hv hi

variable [Nontrivial H]

include hf hg hj hv h hc in
theorem chain_upper_spectral_iff (a : Matrix I I ℂ) (b : Matrix J J ℂ)
    (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ X, ∀ y ∈ N ⊔ C, productForm f v a (f X*y) = siteTrace I X * vecForm v y)
    (hb : ∀ Y, ∀ y ∈ C, productForm g v b (g Y*y) = siteTrace J Y * vecForm v y)
    (hw : ∀ Z, ∀ y ∈ C, productForm j v w (j Z*y) = siteTrace (I × J) Z * vecForm v y) :
    ChainUpper v A N C ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      traceLogSequence f v (A ⊔ (N ⊔ C)) a n + traceLogSequence g v (N ⊔ C) b n <
        traceLogSequence j v (A ⊔ N ⊔ C) w n + ε := by
  have h₁ : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  have p := trace_log_converges f hf v hv h₁ a ha
  have q := trace_log_converges g hg v hv (le_sup_right.trans hc) b hb
  have r := trace_log_converges j hj v hv hc w hw
  have hs := (p.add q).sub r
  rw [chain_upper_divergence_iff f hf g hg j hj v hv h hc,← sub_nonpos]
  constructor
  · intro he ε hε
    filter_upwards [hs.eventually (gt_mem_nhds (he.trans_lt hε))] with n hn
    exact (sub_lt_iff_lt_add'.mp hn)
  intro he
  by_contra! hh
  let d := siteDivergence f v (A ⊔ (N ⊔ C)) + siteDivergence g v (N ⊔ C) -
    siteDivergence j v (A ⊔ N ⊔ C)
  have hd : 0 < d := hh
  obtain ⟨n,hn,hn'⟩ := ((hs.eventually (lt_mem_nhds (half_lt_self hd))).and
    (he (d/2) (half_pos hd))).exists
  exact (not_lt_of_ge (le_of_lt hn)) (sub_lt_iff_lt_add'.mpr hn')

end
end Entropy
