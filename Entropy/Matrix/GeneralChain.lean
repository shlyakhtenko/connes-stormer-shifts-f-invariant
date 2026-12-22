import Entropy.Matrix.NoiseSupport
import Entropy.Matrix.MixtureRealization
import Entropy.Matrix.MixtureChain
namespace Entropy
open Matrix VonNeumannAlgebra Filter Topology Set
open scoped InnerProductSpace ComplexOrder Kronecker
noncomputable section
set_option maxHeartbeats 900000
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
   [Nonempty J] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {A N C B : VonNeumannAlgebra H} (v : H)
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))


theorem noise_mixed_chain [Nontrivial H]
    (hf : representsFactor A f) (hg : representsFactor N g)
    (hj : representsFactor (A ⊔ N) j) (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)
    (hv : ‖v‖ = 1) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    MixedChain v f g j (matrixNoise v j) (A ⊔ N ⊔ C) (N ⊔ C) r := by
  let w := matrixNoise v j
  let L := Option ((I × J) × (I × J))
  have hr' := Set.Ioo_subset_Icc_self hr
  have hu := mixed_norm v w r hr' hv (matrix_noise_norm v j hv)
  refine ⟨mixed_realization v w r f _ hr' hu, mixed_realization v w r g _ hr' hu,
    mixed_realization v w r j _ hr' hu,?_⟩
  have he := amplified_join L f hf h
  have hj' := amplified_factor L j hj
  have hc' := amplified_commutant L hc
  have hp := matrix_noise_support v j r hj hc hr
  rw [he] at hj' hc' hp
  have hd := chain_difference_supported (mixedVector v w r) _ _ _ (amplified_factor L f hf)
    (amplified_factor L g hg) hj' (amplified_commutant L h) hc' hu hp
  rw [mixed_divergence_eq v _ r j _ hr',mixed_divergence_eq v _ r f _ hr',
    mixed_divergence_eq v _ r g _ hr',amplified_join L j hj hc, he,
    amplified_join L g hg (le_sup_right.trans hc)]
  exact hd

theorem factor_chain_general [Nontrivial H] (hm : matrixFactor A) (hn : matrixFactor N)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant) (hv : ‖v‖ = 1) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  obtain ⟨I,fi,di,ni,b,hb⟩ := hm
  obtain ⟨J,fj,dj,nj,d,hd⟩ := hn
  obtain ⟨q,hq,_⟩ := commuting_join h b d hb hd
  exact factor_chain_of_mixtures v b d q (matrixNoise v q) hb hd hq h hc hv
    (noise_mixed_chain v b d q hb hd hq h hc hv)
end
end Entropy
