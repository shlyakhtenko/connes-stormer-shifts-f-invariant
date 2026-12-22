import Entropy.Matrix.SpectralGeneration
import Entropy.Matrix.ConditionalCompression
import Entropy.Matrix.ShiftDensity

namespace Entropy
open Matrix MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {G I : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (A : Finset G)

omit [DecidableEq I] [Nonempty I] [IsProbabilityMeasure ν] [MeasurableSingletonClass I] in
theorem spectral_adjoint (hν : ∀ i, 0 < ν.real {i}) (X : Matrix (Config A I) (Config A I) ℂ) :
    let l := eigenLabel (fun i => ν.real {i}) A
    weightedStar (blockWeight (rootMass ν)) (star (pinch l X)) = pinch l X := by
  intro l
  ext i k
  rw [weightedStar,Matrix.of_apply,star_eq_conjTranspose,conjTranspose_apply,
    starRingEnd_apply,star_star,pinch_entry]
  split
  · next he =>
    have h : blockWeight (rootMass ν) i = blockWeight (rootMass ν) k := by
      have ha (j : Config A I) : blockWeight (rootMass ν) j =
          Real.sqrt (productEigenvalue (fun t => ν.real {t}) A j) := by
        unfold blockWeight rootMass productEigenvalue
        rw [Real.sqrt_prod _ (fun _ _ => measureReal_nonneg)]
      rw [ha,ha,show productEigenvalue (fun t => ν.real {t}) A i =
        productEigenvalue (fun t => ν.real {t}) A k from congrArg Subtype.val he]
    rw [h,div_self (Complex.ofReal_ne_zero.mpr (blockWeight_ne (rootMass ν) (fun t =>
      (Real.sqrt_pos.mpr (hν t)).ne') k)),one_mul]
  · rw [mul_zero]

variable {M T : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (m : ModularModel M H)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (j : Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (u : Channel (fullMatrix (Config A I)) M)

set_option maxHeartbeats 600000
theorem centralizer_test_values (hν : ∀ i, 0 < ν.real {i})
    (ha : ∀ a x, m.act a x = ρ a x)
    (hJ : ∀ X, m.J (π (j X) m.ξ) = π (j (weightedStar (blockWeight (rootMass ν)) X)) m.ξ)
    (ω : T →L[ℂ] ℂ) (hw : ∀ x, ⟪m.ξ,π x m.ξ⟫_ℂ = ω x)
    (hu : ω 1 = 1) (hn : ∀ a, ρ a ∈ normalClosure π)
    (hc : ∀ a x, ⟪m.ξ,ρ a (π x m.ξ)⟫_ℂ = ⟪m.ξ,π x (ρ a m.ξ)⟫_ℂ)
    (ht : ∑ i, ν.real {i} = 1) :
    let q := fun i => ν.real {i}
    let d := configMass (A := A) (fun t => (q t : ℂ))
    (∀ i k, ω (j (single i k 1)) = if i = k then d i else 0) →
    Dense (Submodule.span ℂ (separatedWords j ω d) : Set T) →
    (∀ X, ρ (u X) = π (j (pinch (eigenLabel q A) X))) →
    let D := jointDensity (modularPair m) u u
    vonEntropy (marginalA D) = size A * spectralSum q ∧
    vonEntropy D = eigenEntropy q A ∧
    sInf (matrixTestValues (modularPair m) u) = -size A * spectralSum q + eigenEntropy q A := by
  intro q d hp hd hx D
  let l := eigenLabel q A
  have he : diagonal d = eigenDensity q A := by
    unfold eigenDensity
    congr 1
    funext i
    simp [d,configMass,productEigenvalue]
  have hf (X : Matrix (Config A I) (Config A I) ℂ) (y : M) :
      (modularPair m).form (u X) y = ⟪m.ξ,ρ y (π (j (pinch l X)) m.ξ)⟫_ℂ := by
    rw [modular_symmetry,modular_formula,ha,ha,map_star ρ,hx,← map_star,← map_star,hJ,
      spectral_adjoint ν A hν]
  obtain ⟨E,hE⟩ := product_compression π m.ξ j ω d hw ρ hp hu hd hn
  have htst (X : Matrix (Config A I) (Config A I) ℂ) (y : M) :
      (modularPair m).form (u X) (u (E y)) = (modularPair m).form (u X) y := by
    have hv := central_compression_commutes π m.ξ j ω d hw hp (ρ y) (E y)
      (fun Y => hc y _) (hE y)
    rw [he] at hv
    rw [hf,hf,hx,(spectral_block_iff q A _).mp hv]
    simpa only [map_one,ContinuousLinearMap.one_apply] using hE y 1 (pinch l X)
  let μ := Measure.pi (fun _ : A => ν)
  have hμ (i : Config A I) : μ.real {i} = productEigenvalue q A i := by
    simp only [μ,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod,productEigenvalue,q]
  have hD : D = labelDensity μ l := by
    apply density_ext
    apply Matrix.ext
    rintro ⟨i,r⟩ ⟨k,t⟩
    let X := single k i (1 : ℂ)
    let Y := single r t (1 : ℂ)
    refine Eq.trans (hf X (u Y)) ?_
    refine Eq.trans ?_ (spectral_trace_pair q A μ hμ X Y).symm
    rw [hc,hx,← ContinuousLinearMap.mul_apply,← map_mul,← map_mul,hw,
      local_diagonal_trace j ω d hp,he]
    exact trace_pinch_right l X Y _
  obtain ⟨hj,hm,hb,_⟩ := spectral_pair_entropies q A μ hμ ht
  refine ⟨hD.symm ▸ hm,hD.symm ▸ hj,?_⟩
  rw [conditional_by_compression _ _ E htst]
  change vonEntropy D - vonEntropy (marginalB D) = _
  rw [hD,hj,hb]
  ring

end
end Entropy
