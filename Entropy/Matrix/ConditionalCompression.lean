import Entropy.Matrix.SpectralPair
import Entropy.Matrix.MatrixLimit

namespace Entropy
open Matrix MeasureTheory
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (u : Channel (fullMatrix I) M)

theorem conditional_by_compression (E : Channel M (fullMatrix I))
    (he : ∀ X y, p.form (u X) (u (E y)) = p.form (u X) y) :
    sInf (matrixTestValues p u) = conditionalEntropy (jointDensity p u u) := by
  have hmin : IsLeast (matrixTestValues p u) (conditionalEntropy (jointDensity p u u)) := by
    refine ⟨⟨I,_,_,_,u,rfl⟩,?_⟩
    rintro _ ⟨J,_,_,_,w,rfl⟩
    have h : jointDensity p u (u.comp (E.comp w)) = jointDensity p u w := by
      apply density_ext
      ext i j
      exact he _ _
    rw [← h]
    exact pairing_processing p u u (E.comp w)
  exact hmin.csInf_eq

variable {G : Type} [DecidableEq G] (q : I → ℝ) (A : Finset G)
  [MeasurableSpace (Config A I)] [MeasurableSingletonClass (Config A I)]
  (ν : Measure (Config A I)) [IsProbabilityMeasure ν]
  (hν : ∀ i, ν.real {i} = productEigenvalue q A i)

include hν in
theorem finite_centralizer_conditional (ht : ∑ i, q i = 1) :
    let p := modularPair (hsModel (diagonal (siteAmplitude ν)) (amplitude_star ν) (amplitude_trace ν))
    let u := labelPinching (eigenLabel q A)
    sInf (matrixTestValues p u) = -size A * spectralSum q + eigenEntropy q A := by
  intro p u
  let E := homChannel (A := fullMatrix (Config A I)) (B := fullMatrix (Config A I))
    (StarAlgHom.id ℂ _)
  have he (X Y : Matrix (Config A I) (Config A I) ℂ) :
      p.form (u X) (u (E Y)) = p.form (u X) Y := by
    refine (spectral_trace_pair q A ν hν X Y).trans ?_
    have hd : diagonal (siteAmplitude ν) * diagonal (siteAmplitude ν) = eigenDensity q A := by
      rw [diagonal_mul_diagonal,eigenDensity]
      congr 1
      funext i
      simp [siteAmplitude,rootMass,← sq,← Complex.ofReal_pow,Real.sq_sqrt measureReal_nonneg,← hν]
    have hc : Commute (diagonal (siteAmplitude ν)) (u X) := spectral_root_commutes q A ν hν X
    unfold p
    rw [hs_pairing,amplitude_star,← Matrix.mul_assoc (u X),← hc.eq,Matrix.mul_assoc _ (u X),
      ← Matrix.mul_assoc (diagonal (siteAmplitude ν)),hd]
    rfl
  rw [conditional_by_compression p u E he,conditionalEntropy]
  obtain ⟨hj,_,hm,_⟩ := spectral_pair_entropies q A ν hν ht
  change vonEntropy (labelDensity ν (eigenLabel q A)) -
    vonEntropy (marginalB (labelDensity ν (eigenLabel q A))) = _
  rw [hj,hm]
  ring

end
end Entropy
