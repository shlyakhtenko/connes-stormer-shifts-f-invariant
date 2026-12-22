import Entropy.Matrix.SpatialTransport

namespace Entropy
open Matrix VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 850000
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I]
  {A B C D : VonNeumannAlgebra H}
  (U : H ≃ₗᵢ[ℂ] H) (v : H) (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

def movedChart := (StarAlgHomClass.toStarAlgHom (R := ℂ) U.conjStarAlgEquiv).comp f

theorem spatial_cost (t : ℝ) (x : H →L[ℂ] H) :
    siteCost (movedChart U f) (U v) t (U.conjStarAlgEquiv x) = siteCost f v t x := by
  have h (i j) : siteUnit (movedChart U f) i j = U.conjStarAlgEquiv (siteUnit f i j) := rfl
  simp only [siteCost,traceEnergy,h,← map_star,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,← map_sub,LinearIsometryEquiv.norm_map]

theorem spatial_divergence (h : carriesVN U.conjStarAlgEquiv A B) :
    siteDivergence (movedChart U f) (U v) B = siteDivergence f v A := by
  have hi (t) : siteInf (movedChart U f) (U v) B t = siteInf f v A t := by
    unfold siteInf
    congr 1
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,rfl⟩ := U.conjStarAlgEquiv.surjective x
      exact ⟨y,(h y).mpr hx,(spatial_cost U v f t y).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,(h x).mp hx,spatial_cost U v f t x⟩
  simp only [siteDivergence,siteKernel,hi]

theorem spatial_entropy [Nontrivial H] (hv : ‖v‖ = 1)
    (hm : matrixFactor A) (hc : A ≤ C.commutant)
    (h : carriesVN U.conjStarAlgEquiv A B) (k : carriesVN U.conjStarAlgEquiv C D) :
    factorEntropy (U v) B D = factorEntropy v A C := by
  obtain ⟨J,fj,dj,nj,g,hg⟩ := hm
  have hb : representsFactor B (movedChart U g) := by
    intro x
    obtain ⟨a,rfl⟩ := U.conjStarAlgEquiv.surjective x
    refine ((h a).symm.trans (hg a)).trans ?_
    exact ⟨fun ⟨b,he⟩ => ⟨b,congrArg U.conjStarAlgEquiv he⟩,
      fun ⟨b,he⟩ => ⟨b,U.conjStarAlgEquiv.injective he⟩⟩
  have hd : B ≤ D.commutant := by
    intro x hx
    obtain ⟨a,rfl⟩ := U.conjStarAlgEquiv.surjective x
    exact (k.commutant a).mp (hc ((h a).mpr hx))
  rw [factor_entropy_eq _ hb _ ((U.norm_map v).trans hv) hd,factor_entropy_eq _ hg _ hv hc,
    traceConditional,traceConditional,spatial_divergence U v g (h.join k)]

end
end Entropy
