import Entropy.Matrix.CorrectShift
import Entropy.Matrix.BlockSpectral
import Entropy.Matrix.SiteSpans
import Entropy.Matrix.ShiftAsymptotic

namespace Entropy
open Matrix Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {H K J Λ : Type} [Group J] [Infinite J] [CommGroup Λ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

structure ShiftModel (d : Λ →* ℝ) (M : VonNeumannAlgebra H) (ξ : H)
    (U : J →* (H ≃ₗᵢ[ℂ] H)) (I : Type) [Fintype I] [DecidableEq I] where
  nonzero : ξ ≠ 0
  separates : ∀ a ∈ M, a ξ = 0 → a = 0
  factor : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
    ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)
  total : spectralTotal d M ξ
  generates : spectralGenerates d M ξ
  fixed : ∀ i, U i ξ = ξ
  stable : ∀ i a, a ∈ M ↔ (U i).conjStarAlgEquiv a ∈ M
  asymptotic : asymptoticAction cofinite M ξ U
  F : J → Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)
  p : I → Λ
  spans : spansProduct M ξ {x | ∃ g i k, x = siteUnit (F g) i k}
  commute : ∀ i j, i ≠ j → ∀ X Y, Commute (F i X) (F j Y)
  eigen : ∀ i a b, stateEigen M ξ (d (p a / p b)) (siteUnit (F i) a b)
  shift : ∀ i j a b, (U i).conjStarAlgEquiv (siteUnit (F j) a b) = siteUnit (F (i*j)) a b

variable {I I₂ : Type} [Fintype I] [DecidableEq I] [Fintype I₂] [DecidableEq I₂]
  {M : VonNeumannAlgebra H} {ξ : H} {N : VonNeumannAlgebra K} {η : K}
  {U : J →* (H ≃ₗᵢ[ℂ] H)} {V : J →* (K ≃ₗᵢ[ℂ] K)} {d : Λ →* ℝ}

theorem model_extension (A : ShiftModel d M ξ U I) (B : ShiftModel d N η V I₂)
    (hd : Function.Injective d) (hp : ∀ g, 0 < d g)
    (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
    (hφ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (he : ∀ i (a : (stateCentralizer M ξ).toStarSubalgebra),
      centralGraph _ _ θ ((U i).conjStarAlgEquiv a.val) ((V i).conjStarAlgEquiv (θ a).val))
    (h : ∀ g, matchedCorner M ξ N η θ (d g)) :
    ∃ (W : H ≃ₗᵢ[ℂ] K) (χ : J →* (Λ →* Circle)) (D : K ≃ₗᵢ[ℂ] K),
      W ξ = η ∧ (∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ N) ∧
      (∀ a : (stateCentralizer M ξ).toStarSubalgebra, W.conjStarAlgEquiv a.val = (θ a).val) ∧
      phaseIntertwines d U V W (fun i g => χ i g) M ξ ∧
      D η = η ∧ (∀ a, a ∈ N ↔ D.conjStarAlgEquiv a ∈ N) ∧
      (∀ i a b, D.conjStarAlgEquiv (siteUnit (B.F i) a b) =
        (χ i (B.p a / B.p b) : ℂ) • siteUnit (B.F i) a b) ∧
      (∀ a, a ∈ M ↔ (W.trans D).conjStarAlgEquiv a ∈ N) ∧
      ∀ i x, V i (D (W x)) = D (W (U i x)) := by
  letI : Nontrivial H := ⟨ξ,0,A.nonzero⟩
  letI : Nontrivial K := ⟨η,0,B.nonzero⟩
  obtain ⟨W,χ,hw,hm,hwθ,ht,hy⟩ := twisted_extension d hφ B.factor hp A.nonzero U V
    A.fixed B.fixed A.stable B.stable he A.asymptotic B.asymptotic A.factor A.separates h hd
    A.total B.total A.generates B.generates
  have e (i k) : siteUnit (B.F i) k k ∈ stateCentralizer N η := by
    have hz := B.eigen i k k
    rw [div_self',map_one d] at hz
    apply (stateCentralizer_iff _ _ _).mpr
    refine ⟨hz.1,fun b hb => ?_⟩
    have h' := hz.2 b hb
    rw [Complex.ofReal_one,one_mul] at h'
    exact h'
  obtain ⟨D,hD⟩ := correct_shift d U V W B.F B.spans B.commute e B.p χ B.eigen B.shift
    A.fixed B.fixed hw hm ht hy
  exact ⟨W,χ,D,hw,hm,hwθ,ht,hD⟩

end
end Entropy
