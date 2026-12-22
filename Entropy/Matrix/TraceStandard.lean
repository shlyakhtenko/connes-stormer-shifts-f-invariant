import Entropy.Matrix.RelativeHorizontal
import Entropy.Matrix.RelativeColumnTest
import Entropy.Matrix.RelativeLogColumn
import Entropy.Matrix.ChainSpectral

namespace Entropy
open WithLp ClosedSubmodule Matrix Filter VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (f : Matrix ι ι ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (B : VonNeumannAlgebra H)
  (z : Matrix ι ι ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace ι (single i j 1))
  (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
  (hs : ∀ a ∈ B, a v = 0 → a = 0)
local notation "ψ" => productPositive f v B z

include hs hz in
theorem trace_graph_separating :
    relativeTomitaGraph B v ψ ⊓ (relativeTomitaGraph B v ψ).mulI = ⊥ := by
  refine graph_separating_axes _ (fun _ _ => relative_graph_rotate B v ψ)
    (relative_horizontal_zero B v ψ hs ((Fintype.card ι : ℝ)^2) ?_)
    (relative_vertical_zero B v ψ (fun p : ι × ι => productVector f v z p.1 p.2) hs ?_)
  · intro a
    change _ ≤ _ * (productForm f v z (star a.val * a.val)).re
    rw [trace_energy_form f v z hz, Complex.ofReal_re]
    exact trace_dominates f v a.val
  · intro a
    change productForm f v z a.val = _
    simp only [productForm, LinearMap.sum_apply, Fintype.sum_prod_type]
    rfl

def traceStandard (hz : ∀ i j, (star z * z) i j = siteTrace ι (single i j 1))
    (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ B, a v = 0 → a = 0) :
    StandardSubspace (WithLp 2 (H × (productPositive f v B z).GNS)) :=
  ⟨relativeTomitaGraph B v ψ, trace_graph_separating f v B z hz hs,
    relative_graph_cyclic B v ψ hc⟩

def standardLogApprox (T : StandardSubspace H) (n : ℕ) :=
  cfc (logWindow (logCut n) (1-logCut n)) (standardResolvent T)

include hc hs hz in
theorem trace_standard_coefficient [Nontrivial H] (n : ℕ) :
    ⟪firstColumn v, standardLogApprox (traceStandard f v B z hz hc hs) n (firstColumn v)⟫_ℝ =
      traceLogSequence f v B z n := by
  unfold standardLogApprox
  rw [relative_log_column B v ψ (traceStandard f v B z hz hc hs) rfl]
  change ⟪toLp 2 (v,(0 : (productPositive f v B z).GNS)),
    toLp 2 (modularLogApprox B v ψ n v,0)⟫_ℝ = _
  simp only [prod_inner_apply, inner_zero_left, add_zero, traceLogSequence]
theorem trace_standard_limit [Nontrivial H] {A C : VonNeumannAlgebra H}
    (hf : representsFactor A f) (hv : ‖v‖ = 1) (h : A ≤ C.commutant)
    (hz : ∀ i j, (star z * z) i j = siteTrace ι (single i j 1))
    (hc : DenseRange (fun a : (A ⊔ C).toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ A ⊔ C, a v = 0 → a = 0) :
    Tendsto (fun n =>
      ⟪firstColumn v, standardLogApprox (traceStandard f v (A ⊔ C) z hz hc hs) n
        (firstColumn v)⟫_ℝ) atTop (𝓝 (siteDivergence f v (A ⊔ C))) := by
  simp_rw [trace_standard_coefficient]
  exact trace_log_converges f hf v hv h z (product_factorizes f hf h v z (siteTrace ι) hz)

end
end Entropy
