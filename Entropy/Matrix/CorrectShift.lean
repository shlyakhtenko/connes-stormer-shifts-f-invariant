import Entropy.Matrix.SiteAgreement
import Entropy.Matrix.SiteCorrection
import Entropy.Matrix.TwistedExtension
namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

variable {G : Type} [CommGroup G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))




variable {J : Type} [Group J] (U : J →* (H ≃ₗᵢ[ℂ] H)) (V : J →* (K ≃ₗᵢ[ℂ] K))
    (W : H ≃ₗᵢ[ℂ] K) (c : J → G → Circle)


theorem correct_shift {I : Type} [Fintype I] [DecidableEq I]
    (F : J → Matrix I I ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hs : spansProduct N η {x | ∃ g i k, x = siteUnit (F g) i k})
    (hc : ∀ i j, i ≠ j → ∀ X Y, Commute (F i X) (F j Y))
    (hd : ∀ i k, siteUnit (F i) k k ∈ stateCentralizer N η)
    (p : I → G) (χ : J →* (G →* Circle))
    (hp : ∀ i a b, stateEigen N η (d (p a / p b)) (siteUnit (F i) a b))
    (hv : ∀ i j a b, (V i).conjStarAlgEquiv (siteUnit (F j) a b) = siteUnit (F (i*j)) a b)
    (hU : ∀ i, U i ξ = ξ) (hV : ∀ i, V i η = η)
    (hw : W ξ = η) (hm : ∀ a, a ∈ M ↔ W.conjStarAlgEquiv a ∈ N)
    (ht : phaseIntertwines d U V W (fun i g => χ i g) M ξ)
    (hy : ∀ g (y : homogeneousSpace N η (d g)), ∃ x : homogeneousSpace M ξ (d g),
        W.conjStarAlgEquiv x.val = y.val) :
    ∃ D : K ≃ₗᵢ[ℂ] K, D η = η ∧ (∀ a, a ∈ N ↔ D.conjStarAlgEquiv a ∈ N) ∧
      (∀ i a b, D.conjStarAlgEquiv (siteUnit (F i) a b) =
        (χ i (p a / p b) : ℂ) • siteUnit (F i) a b) ∧
      (∀ a, a ∈ M ↔ (W.trans D).conjStarAlgEquiv a ∈ N) ∧
      ∀ i x, V i (D (W x)) = D (W (U i x)) := by
  obtain ⟨D,hD,hN,e⟩ := site_correction F hs hc hd χ p
  refine ⟨D,hD,hN,e,fun a => (hm a).trans (hN _),?_⟩
  intro i
  let A := D.trans (V i)
  let B := W.symm.trans ((U i).trans (W.trans D))
  have h : A = B := by
    apply agree_on_sites hs
    · change V i (D η) = D (W (U i (W.symm η)))
      rw [hD,hV,show W.symm η = ξ from W.symm_apply_eq.mpr hw.symm,hU,hw,hD]
    rintro _ ⟨j,a,b,rfl⟩
    let g := p a / p b
    obtain ⟨x,hx⟩ := hy g ⟨_,hp j a b⟩
    change W.conjStarAlgEquiv x.val = siteUnit (F j) a b at hx
    have k := ht i g x.val x.property
    dsimp only at k
    rw [hx,hv] at k
    change (V i).conjStarAlgEquiv (D.conjStarAlgEquiv (siteUnit (F j) a b)) =
      D.conjStarAlgEquiv (W.conjStarAlgEquiv ((U i).conjStarAlgEquiv
        (W.conjStarAlgEquiv.symm (siteUnit (F j) a b))))
    rw [e,map_smul,hv,← hx,W.conjStarAlgEquiv.symm_apply_apply]
    have kn : (χ i g : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)
    apply smul_right_injective _ kn
    dsimp only
    rw [← map_smul D.conjStarAlgEquiv,← k,e,smul_smul,map_mul χ,MonoidHom.mul_apply,Circle.coe_mul]
  intro x
  have k := DFunLike.congr_fun h (W x)
  change V i (D (W x)) = D (W (U i (W.symm (W x)))) at k
  rwa [W.symm_apply_apply] at k

end
end Entropy
