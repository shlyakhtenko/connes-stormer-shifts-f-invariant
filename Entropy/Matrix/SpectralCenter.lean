import Entropy.Matrix.SpectralPair

namespace Entropy
open Matrix Finset MeasureTheory
noncomputable section
variable {I K G : Type} [Fintype I] [DecidableEq I] [DecidableEq K]

theorem block_center_iff (r : I → K) (hr : Function.Surjective r)
    (X : Matrix I I ℂ) :
    (∀ Y, pinch r Y = Y → Commute X Y) ↔
      ∃ c : K → ℂ, X = diagonal (fun i => c (r i)) := by
  constructor
  · intro h
    have he (i j : I) (hij : r i = r j) : X i i = X j j := by
      have hm := h (single i j 1) (by rw [pinch_single,if_pos hij])
      have hx := congrArg (fun Z : Matrix I I ℂ => Z i j) hm.eq
      simpa [Matrix.mul_single_apply_same,Matrix.single_mul_apply_same] using hx
    choose t ht using hr
    refine ⟨fun k => X (t k) (t k),?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact he _ _ (ht _).symm
    · have hm := h (single j j 1) (by rw [pinch_single,if_pos rfl])
      have hx := congrArg (fun Z : Matrix I I ℂ => Z i j) hm.eq
      rw [diagonal_apply_ne _ hij]
      simpa [Matrix.mul_single_apply_same,Matrix.mul_apply,Matrix.single_apply,Ne.symm hij] using hx
  · rintro ⟨c,rfl⟩ Y hY
    change diagonal _ * Y = Y * diagonal _
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases h : r i = r j
    · rw [h,mul_comm]
    · have hy : Y i j = 0 := by
        calc
          Y i j = pinch r Y i j := by rw [hY]
          _ = 0 := by rw [pinch_entry,if_neg h]
      rw [hy,mul_zero,zero_mul]

variable [DecidableEq G] (q : I → ℝ) (A : Finset G)

omit [DecidableEq I] in
theorem eigen_label_onto : Function.Surjective (eigenLabel q A) := by
  rintro ⟨x,hx⟩
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  exact ⟨w,rfl⟩

theorem spectral_center (X : Matrix (Config A I) (Config A I) ℂ) :
    (∀ Y, Commute (eigenDensity q A) Y → Commute X Y) ↔
      ∃ c : ↥(productSpectrum q A) → ℂ, X = diagonal (fun i => c (eigenLabel q A i)) := by
  simp_rw [spectral_block_iff]
  exact block_center_iff _ (eigen_label_onto q A) X

theorem spectral_center_weights (t : ↥(productSpectrum q A)) :
    (eigenDensity q A * labelProjection (eigenLabel q A) t).trace = (eigenLaw q A t : ℂ) := by
  rw [eigenDensity,labelProjection,diagonal_mul_diagonal,Matrix.trace,eigenLaw,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  simp only [diag_apply,diagonal_apply_eq]
  split <;> simp

theorem center_eigen_entropy :
    spectralSum (fun t => (eigenDensity q A * labelProjection (eigenLabel q A) t).trace.re) =
      eigenEntropy q A := by
  simp only [spectral_center_weights,Complex.ofReal_re,eigenEntropy]

theorem finite_spectral_pair [Nonempty I] (hq : ∀ i, 0 < q i) (ht : ∑ i, q i = 1) :
    ∃ ρ : Density (Config A I × Config A I),
      (∀ X Y : Matrix (Config A I) (Config A I) ℂ,
        (ρ.matrix * (Matrix.kronecker X Yᵀ)).trace =
          (eigenDensity q A * (pinch (eigenLabel q A) X * Y)).trace) ∧
      vonEntropy ρ = eigenEntropy q A ∧
      vonEntropy (marginalA ρ) = size A * spectralSum q ∧
      vonEntropy (marginalB ρ) = size A * spectralSum q ∧
      mutualInfo ρ = 2 * size A * spectralSum q - eigenEntropy q A := by
  letI : MeasurableSpace (Config A I) := ⊤
  letI : MeasurableSingletonClass (Config A I) := ⟨fun _ => trivial⟩
  have hp (w : Config A I) : 0 < productEigenvalue q A w :=
    prod_pos fun _ _ => hq _
  obtain ⟨ν,hprob,hν⟩ := finite_site_law _ hp (product_mass_total q A ht)
  letI : IsProbabilityMeasure ν := hprob
  refine ⟨labelDensity ν (eigenLabel q A),?_,spectral_pair_entropies q A ν hν ht⟩
  intro X Y
  let p := modularPair (hsModel (diagonal (siteAmplitude ν)) (amplitude_star ν) (amplitude_trace ν))
  let u := labelPinching (eigenLabel q A)
  exact (pairing_trace p u u X Y).trans (spectral_trace_pair q A ν hν X Y)

end
end Entropy
