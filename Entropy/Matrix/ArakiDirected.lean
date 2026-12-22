import Entropy.Matrix.ArakiConditional
import Entropy.Matrix.DirectedIntegral
import Entropy.Matrix.ComplementaryChain

namespace Entropy
open Matrix VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
attribute [local instance] vpGroup vpSpace
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] [Nonempty I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)
  (v : H) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)


include hf hv h in
theorem araki_conditioning_mono {L : VonNeumannAlgebra H} (hl : A ≤ L.commutant)
    (hn : N ≤ L) {c d : ℝ} (hc : HasConditionalValue f v hv A N c)
    (hd : HasConditionalValue f v hv A L d) : d ≤ c := by
  rw [(araki_conditional_iff f hf v hv hl _).mp hd,(araki_conditional_iff f hf v hv h _).mp hc]
  exact trace_conditional_anti f v hv A hn

include hf hv in
theorem araki_conditioning_directed (D : Set (VonNeumannAlgebra H))
    (hne : D.Nonempty) (hd : DirectedOn (· ≤ ·) D) (ha : A ≤ (sSup D).commutant) :
    ∃ c, HasConditionalValue f v hv A (sSup D) c ∧
      IsGLB {d | ∃ L ∈ D, HasConditionalValue f v hv A L d} c := by
  refine ⟨_,(araki_conditional_iff f hf v hv ha _).mpr rfl,?_⟩
  have he : {d | ∃ L ∈ D, HasConditionalValue f v hv A L d} = traceConditional f v A '' D := by
    ext d
    have hm (L : VonNeumannAlgebra H) (hl : L ∈ D) : A ≤ L.commutant :=
      vn_commute_flip ((le_sSup hl).trans (vn_commute_flip ha))
    constructor
    · rintro ⟨L,hl,hc⟩
      exact ⟨L,hl,((araki_conditional_iff f hf v hv (hm L hl) d).mp hc).symm⟩
    rintro ⟨L,hl,rfl⟩
    exact ⟨L,hl,(araki_conditional_iff f hf v hv (hm L hl) _).mpr rfl⟩
  rw [he]
  exact directed_conditional f v D hne hd hv A

variable [Nontrivial H]

include hv in
theorem factor_chain_either (hm : matrixFactor A) (hn : matrixFactor N) (hc : A ≤ N.commutant)
    {C : VonNeumannAlgebra H} (hj : A ⊔ N ≤ C.commutant)
    (hp : partitionLimit C ∨ partitionLimit (A ⊔ N ⊔ C).commutant) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  rcases hp with h₁|h₂
  · exact factor_chain v hv hm hn hc h₁ hj
  exact complementary_chain v hv hm hn hc h₂ hj

end
end Entropy
