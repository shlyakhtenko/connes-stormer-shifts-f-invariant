import Entropy.Matrix.DiskReflection
import Entropy.Matrix.DiskAnalytic
import Entropy.Matrix.ImaginarySolution

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


local notation "S" => orbitStandard M ξ hc hs
local notation "C" => tomitaDifference S
local notation "A" => tomitaSum S
local notation "B" => tomitaComplement S

open scoped ComplexConjugate

def polarSeries (b : H →L[ℂ] H) (v : H) :=
  diskSeries S (tomitaAbsolute S * polarMirror S b * tomitaAbsolute S) v

theorem polar_series_commutation (b : H →L[ℂ] H) (hb : b ∈ M.commutant)
    (hsb : IsSelfAdjoint b) (y : H →L[ℂ] H) (hy : y ∈ M.commutant)
    (v w : H) (z : ℂ) (hz : ‖z‖ < 1) :
    ⟪star y ((tomitaAbsolute S ^ 4) w),polarSeries M ξ hc hs b v z⟫_ℂ =
      ⟪polarSeries M ξ hc hs b w (-conj z),y ((tomitaAbsolute S ^ 4) v)⟫_ℂ := by
  let L := tomitaAbsolute S ^ 4
  let f := fun t => ⟪star y (L w),polarSeries M ξ hc hs b v t⟫_ℂ
  let g := fun t => ⟪y (L v),polarSeries M ξ hc hs b w t⟫_ℂ
  have hd (a u : H) (t : ℂ) (ht : ‖t‖ < 1) :
      DifferentiableAt ℂ (fun p => ⟪a,polarSeries M ξ hc hs b u p⟫_ℂ) t :=
    (innerSL ℂ a).differentiableAt.comp t (disk_series_diff S _ u ht)
  have he (t : ℂ) (ht : ‖t‖ < 1) (hr : t.re = 0) : f t = conj (g t) := by
    obtain ⟨x,hx,hsa,_,h⟩ := imaginary_solution M ξ hc hs b hb hsb ht hr
    have hh (u : H) : polarSeries M ξ hc hs b u t = x (L u) := h u
    dsimp only [f,g]
    rw [inner_conj_symm,hh,hh,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.mul_apply y,
      ← mem_commutant_iff.mp hy _ hx,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_right x,← ContinuousLinearMap.star_eq_adjoint,
      hsa.star_eq]
  have h := disk_reflection f g (hd _ _) (hd _ _) he z hz
  dsimp only [f,g] at h
  rwa [inner_conj_symm] at h

end
end Entropy
