import Entropy.Matrix.MatrixNoise
import Entropy.Matrix.SupportedChain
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


theorem matrix_noise_support (r : ℝ) (hf : representsFactor A f)
    (hc : A ≤ C.commutant) (hr : r ∈ Ioo (0:ℝ) 1) :
    orbitSupport (amplifiedAlgebra (Option (I × I)) A ⊔ amplifiedAlgebra (Option (I × I)) C)
      (mixedVector v (matrixNoise v f) r) ∈ amplifiedAlgebra (Option (I × I)) C := by
  let L := Option (I × I)
  apply support_in_conditioning _ _ (amplified_factor L f hf) (amplified_commutant L hc)
  intro X hx he y hy
  rw [← amplified_join L f hf hc] at hx
  obtain ⟨x,_,rfl⟩ := amplified_rep L _ hx
  obtain ⟨a,rfl⟩ := (amplified_factor L f hf y).mp hy
  exact matrix_noise_annihilator v r f hr x he a

theorem chain_difference_supported [Nontrivial H]
    (hf : representsFactor A f) (hg : representsFactor N g)
    (hj : representsFactor (A ⊔ N) j) (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant)
    (hv : ‖v‖ = 1) (hp : orbitSupport (A ⊔ N ⊔ C) v ∈ C) :
    siteDivergence j v (A ⊔ N ⊔ C) - siteDivergence f v (A ⊔ N ⊔ C) =
      siteDivergence g v (N ⊔ C) := by
  have he := factor_chain_supported v ⟨I,inferInstance,inferInstance,inferInstance,f,hf⟩ ⟨J,inferInstance,inferInstance,inferInstance,g,hg⟩ h hc hv hp
  have ha : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  rw [factor_entropy_eq j hj v hv hc,factor_entropy_eq g hg v hv (le_sup_right.trans hc),
    factor_entropy_eq f hf v hv ha] at he
  unfold traceConditional at he
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),← sup_assoc] at he
  linarith
end
end Entropy
