import Entropy.Matrix.ProductEigenvalues

namespace Entropy
open Matrix Finset MeasureTheory
noncomputable section
variable {G I : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
  (q : I → ℝ) (A : Finset G)

def eigenDensity := diagonal (fun i : Config A I => (productEigenvalue q A i : ℂ))

theorem spectral_block_iff (X : Matrix (Config A I) (Config A I) ℂ) :
    Commute (eigenDensity q A) X ↔ pinch (eigenLabel q A) X = X := by
  have he (i j) : eigenLabel q A i = eigenLabel q A j ↔
      (productEigenvalue q A i : ℂ) = (productEigenvalue q A j : ℂ) := by
    rw [Complex.ofReal_inj]
    exact Subtype.ext_iff
  constructor
  · intro h
    ext i j
    rw [pinch_entry]
    split
    · rfl
    · next hne =>
      have hx := congrArg (fun Y : Matrix (Config A I) (Config A I) ℂ => Y i j) h.eq
      dsimp only [eigenDensity] at hx
      rw [diagonal_mul,mul_diagonal,mul_comm (X i j)] at hx
      exact (by_contra fun hn => hne ((he i j).mpr (mul_right_cancel₀ (Ne.symm hn) hx)))
  · intro h
    change eigenDensity q A * X = X * eigenDensity q A
    ext i j
    rw [eigenDensity,diagonal_mul,mul_diagonal]
    by_cases hij : eigenLabel q A i = eigenLabel q A j
    · rw [(he i j).mp hij,mul_comm]
    · have hx : X i j = 0 := by
        calc
          X i j = pinch (eigenLabel q A) X i j := by rw [h]
          _ = 0 := by rw [pinch_entry,if_neg hij]
      rw [hx,mul_zero,zero_mul]

theorem trace_pinch_right {K : Type} [DecidableEq K] (l : I → K)
    (X Y : Matrix I I ℂ) (a : I → ℂ) :
    (diagonal a * (pinch l X * pinch l Y)).trace =
      (diagonal a * (pinch l X * Y)).trace := by
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  rw [diag_apply,diag_apply,diagonal_mul,diagonal_mul,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : l i = l j
  · rw [pinch_entry l Y,if_pos h.symm]
  · rw [pinch_entry l X,if_neg h,zero_mul,zero_mul]

variable [Nonempty I] [MeasurableSpace (Config A I)] [MeasurableSingletonClass (Config A I)]
  (ν : Measure (Config A I)) [IsProbabilityMeasure ν]
  (hν : ∀ i, ν.real {i} = productEigenvalue q A i)

include hν in
omit [Nonempty I] [MeasurableSingletonClass (Config A I)] [IsProbabilityMeasure ν] in
theorem spectral_root_commutes (X : Matrix (Config A I) (Config A I) ℂ) :
    Commute (diagonal (siteAmplitude ν)) (pinch (eigenLabel q A) X) := by
  change diagonal (siteAmplitude ν) * _ = _ * diagonal (siteAmplitude ν)
  ext i j
  rw [diagonal_mul,mul_diagonal,pinch_entry]
  split
  · next h =>
    have he : productEigenvalue q A i = productEigenvalue q A j := congrArg Subtype.val h
    simp only [siteAmplitude,rootMass,hν,he,mul_comm]
  · simp

include hν in
theorem spectral_trace_pair (X Y : Matrix (Config A I) (Config A I) ℂ) :
    let p := modularPair (hsModel (diagonal (siteAmplitude ν)) (amplitude_star ν) (amplitude_trace ν))
    let u := labelPinching (eigenLabel q A)
    p.form (u X) (u Y) = (eigenDensity q A * (pinch (eigenLabel q A) X * Y)).trace := by
  intro p u
  have he : diagonal (siteAmplitude ν) * diagonal (siteAmplitude ν) = eigenDensity q A := by
    rw [diagonal_mul_diagonal,eigenDensity]
    congr 1
    funext i
    simp [siteAmplitude,rootMass,← sq,← Complex.ofReal_pow,Real.sq_sqrt measureReal_nonneg,← hν]
  have hc : Commute (diagonal (siteAmplitude ν)) (u X) := spectral_root_commutes q A ν hν X
  unfold p
  rw [hs_pairing,amplitude_star,← Matrix.mul_assoc (u X),← hc.eq,Matrix.mul_assoc _ (u X),
    ← Matrix.mul_assoc,he]
  exact trace_pinch_right (eigenLabel q A) X Y _

include hν in
theorem spectral_pair_entropies (ht : ∑ i, q i = 1) :
    let ρ := labelDensity ν (eigenLabel q A)
    vonEntropy ρ = eigenEntropy q A ∧
      vonEntropy (marginalA ρ) = size A * spectralSum q ∧
      vonEntropy (marginalB ρ) = size A * spectralSum q ∧
      mutualInfo ρ = 2 * size A * spectralSum q - eigenEntropy q A := by
  intro ρ
  obtain ⟨hj,hm⟩ := label_density_entropy ν (eigenLabel q A)
  simp_rw [hν] at hj hm
  have h : vonEntropy ρ = eigenEntropy q A := hj
  have h₁ : vonEntropy (marginalA ρ) = size A * spectralSum q :=
    hm.trans (word_mass_entropy q ht A)
  have h₂ : vonEntropy (marginalB ρ) = size A * spectralSum q :=
    (marginal_entropy_exchange _ (modular_symmetry _) (labelPinching (eigenLabel q A))
      (labelPinching (eigenLabel q A))).trans h₁
  refine ⟨h,h₁,h₂,?_⟩
  rw [mutualInfo,h₁,h₂,h]
  ring

end
end Entropy
