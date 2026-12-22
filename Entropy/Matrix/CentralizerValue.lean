import Entropy.Matrix.ShiftIrreducible
import Entropy.Matrix.SpectralAction
import Entropy.Matrix.ShiftValue

namespace Entropy
open MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] vpGroup vpSpace labelShift
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  {ι : Type} [DecidableEq ι] [Fintype ι]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (m : ModularModel (vnData N) H)
  (α : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))


open scoped Classical

theorem normalize_spectral_factor (P : Prop) [Decidable P] (t : ℝ)
    (hc : ∀ a : vnData N, (∀ b : vnData N, Commute a b) → ∃ c : ℂ, a = c • (1 : vnData N))
    (hv : actionValue (modularPair m) (concretePredual N) α =
      some (if P then ((2*t : ℝ) : EReal) else ⊤)) :
    let μ := labelMeasure pointLaw ι
    let β := inducedAction (label_preserving (ι := ι) pointLaw)
    ∃ c : CenterRestriction (modularPair m) (concretePredual N) α
        (probabilityPair μ) (functionPredual μ) β,
      normalizedActionValue (modularPair m) (concretePredual N) α
        (probabilityPair μ) (functionPredual μ) β c = some (if P then (t : EReal) else ⊤) := by
  intro μ β
  by_cases h : P
  · rw [if_pos h] at hv
    simpa only [if_pos h] using normalized_factor_value _ _ _ hc t hv
  rw [if_neg h] at hv
  obtain ⟨c⟩ := scalar_center (modularPair m) (concretePredual N) α
    (probabilityPair μ) (functionPredual μ) β hc (singleton_scalars μ)
    (modular_normal (multiplicationModel (boundedFunctions μ)) (functionPredual μ) function_normal 1)
  refine ⟨c,?_⟩
  unfold normalizedActionValue
  rw [hv,show actionValue (probabilityPair μ) (functionPredual μ) β = some ((0 : ℝ) : EReal)
    from point_value ι]
  simp [normalizeCenter,summablePair,h,EReal.coe_mul_top_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]

theorem vn_spectral_values {T : AlgebraData} (S : TensorSystem (FreeGroup ι) T)
    (φ : Channel T (vnData N))
    (hg : Generating (concretePredual N) S α φ)
    (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)
    (hi : ∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b)
    (hc : ∀ a : vnData N, (∀ b : vnData N, Commute a b) → ∃ c : ℂ, a = c • (1 : vnData N))
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
    (u : ChannelFamily (vnData N) (fun A : Finset (FreeGroup ι) => Config A I))
    (hr : ∀ A, u.ch A = projectedRestriction S r φ A)
    (ht : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (hrank : 1 ≤ Fintype.card ι) (hν : ∀ i, 0 < ν.real {i})
    (hd : ∀ A, let D := jointDensity (modularPair m) (u.ch A) (u.ch A)
      let q := fun i => ν.real {i}
      vonEntropy (marginalA D) = size A * spectralSum q ∧
      vonEntropy D = eigenEntropy q A ∧
      sInf (matrixTestValues (modularPair m) (u.ch A)) = -size A * spectralSum q + eigenEntropy q A) :
    let q := fun i => ν.real {i}
    let μ := labelMeasure pointLaw ι
    let γ := inducedAction (label_preserving (ι := ι) pointLaw)
    ∃ c : CenterRestriction (modularPair m) (concretePredual N) α
        (probabilityPair μ) (functionPredual μ) γ,
      normalizedActionValue (modularPair m) (concretePredual N) α
        (probabilityPair μ) (functionPredual μ) γ c =
        some (if Fintype.card ι = 1 ∨ ∀ i j, q i = q j then (spectralSum q : EReal) else ⊤) := by
  intro q
  have hn := modular_normal m (concretePredual N) (by
    intro x y
    obtain ⟨w,hw⟩ := vn_normal N x y
    refine ⟨w,fun a => ?_⟩
    erw [ha]
    exact hw a)
  have hv := spectral_action_value (modularPair m) (concretePredual N) α S r φ u
    hr ht hi (modular_symmetry m) hn hg q hν (by simp [q]) hrank hd
  exact normalize_spectral_factor N m α (Fintype.card ι = 1 ∨ ∀ i j, q i = q j) (spectralSum q) hc hv

theorem free_rank_infinite (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    Infinite (FreeGroup κ) := by
  classical
  by_contra hf
  haveI : Finite (FreeGroup κ) := not_infinite_iff_finite.mp hf
  letI := Fintype.ofFinite (FreeGroup κ)
  have h := volume_top (ι := κ) (by exact_mod_cast (Fintype.card_pos (α := κ)))
  obtain ⟨n,hn⟩ := (h.eventually (Filter.eventually_gt_atTop
    (Fintype.card (FreeGroup κ) : ℝ))).exists
  exact hn.not_ge (Nat.cast_le.mpr (Finset.card_le_univ (ball κ n)))

theorem centralizer_shift_normalized (ι : Type) [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (hν : ∀ i, 0 < ν.real {i}) :
    let G := FreeGroup ι
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let q := fun i => ν.real {i}
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (P : Channel T T),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ A (i k : Config A I), P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if blockWeight q i = blockWeight q k then
          tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0) ∧
      ∃ (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
        (m : ModularModel (vnData V) p.GNS),
        (∀ x, (φ x : V.toStarSubalgebra).val = p.gnsStarAlgHom (P x)) ∧
        Generating (concretePredual V) S α φ ∧ m.ξ = cyclicVector p ∧
        (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) ∧
        (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
        let μ := labelMeasure pointLaw ι
        let γ := inducedAction (label_preserving (ι := ι) pointLaw)
        ∃ c : CenterRestriction (modularPair m) (concretePredual V) α
            (probabilityPair μ) (functionPredual μ) γ,
          normalizedActionValue (modularPair m) (concretePredual V) α
            (probabilityPair μ) (functionPredual μ) γ c =
            some (if Fintype.card ι = 1 ∨ ∀ i j, q i = q j then (spectralSum q : EReal) else ⊤) := by
  intro G T p V q
  obtain ⟨S,b,P,hb,hP,φ,β,m',hφ,hg,hξ,ha,hi,_,r,u,hu,tu,_,hd⟩ := centralizer_shift_data ν G hν
  refine ⟨S,b,P,hb,hP,φ,β,m',hφ,hg,hξ,ha,hi,?_⟩
  haveI : Infinite G := free_rank_infinite ι
  exact vn_spectral_values ν V m' β S φ hg ha hi (matrix_centralizer_factor ν G hν)
    r u hu tu Fintype.card_pos hν hd

end
end Entropy
