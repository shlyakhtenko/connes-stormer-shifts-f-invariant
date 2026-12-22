import Entropy.Matrix.CyclicChain
import Entropy.Matrix.MixtureLimit

namespace Entropy
open Matrix VonNeumannAlgebra Filter Topology Set
open scoped InnerProductSpace ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 900000
attribute [local instance] vpGroup vpSpace
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
   [Nonempty J] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {A N C B : VonNeumannAlgebra H} (v : H)
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

variable {κ : Type} [Fintype κ] (w : κ → H)

def MixedChain (M L : VonNeumannAlgebra H) (r : ℝ) : Prop :=
  RealizesMixture f v M w r ∧ RealizesMixture g v L w r ∧ RealizesMixture j v M w r ∧
  mixtureDivergence j v M w r - mixtureDivergence f v M w r = mixtureDivergence g v L w r

theorem mixed_chain_limit {M L : VonNeumannAlgebra H}
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, MixedChain v f g j w M L r) :
    siteDivergence j v M - siteDivergence f v M = siteDivergence g v L := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), MixedChain v f g j w M L r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr' using hm r ⟨hr,hr'⟩
  have hu := mixture_divergence_limit j v M w (he.mono fun _ h => h.2.2.1)
  have ha := mixture_divergence_limit f v M w (he.mono fun _ h => h.1)
  have hb := mixture_divergence_limit g v L w (he.mono fun _ h => h.2.1)
  exact tendsto_nhds_unique ((hu.sub ha).congr' (he.mono fun _ h => h.2.2.2)) hb

theorem factor_chain_of_mixtures [Nontrivial H]
    (hf : representsFactor A f) (hg : representsFactor N g)
    (hj : representsFactor (A ⊔ N) j) (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)
    (hv : ‖v‖ = 1)
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, MixedChain v f g j w (A ⊔ N ⊔ C) (N ⊔ C) r) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  have he := mixed_chain_limit v f g j w hm
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  rw [factor_entropy_eq j hj v hv hc,factor_entropy_eq g hg v hv (le_sup_right.trans hc),
    factor_entropy_eq f hf v hv ha]
  unfold traceConditional
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← sup_assoc]
  linarith
end
end Entropy
