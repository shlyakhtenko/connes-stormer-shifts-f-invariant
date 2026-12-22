import Entropy.Matrix.TestFlip
import Entropy.Matrix.OppositeFlip

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {G H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (M : VonNeumannAlgebra H) (ξ : H) (D : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer D η).toStarSubalgebra)
  (W : G → VonNeumannAlgebra K)

variable (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
  (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)

variable {J : Type} [Fintype J] [DecidableEq J] [DecidableEq G]

theorem test_swaps (Ω : L) (V : Set G) (N : VonNeumannAlgebra L)
    (P : G → VonNeumannAlgebra L)
    (d : G → Matrix J J ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (f : G → Matrix J J ℂ →⋆ₐ[ℂ] (L →L[ℂ] L))
    (hd : ∀ x, representsFactor (W x) (d x))
    (hf : ∀ x, representsFactor (P x) (f x))
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    (hp : ∀ x y, x ≠ y → P x ≤ (P y).commutant)
    (t : J → J → ℝ) (he : ∀ x i k, stateEigen D η (t i k) (siteUnit (d x) i k))
    (ψ : D.toStarSubalgebra →+ (L →L[ℂ] L)) (hm : ∀ a b, ψ (a*b) = ψ b * ψ a)
    (hψ : ∀ x i k, ψ ⟨_,(he x i k).1⟩ = siteUnit (f x) k i)
    (hρ : ∀ b, ρ b = ψ (centralElement D η b))
    (hr : ∀ (A : Finset G) (a : D.toStarSubalgebra), a.val ∈ sitesJoin W A → ψ a ∈ sitesJoin P A)
    (hi : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ a b,
      ⟪Ω,(f x a * f y b) Ω⟫_ℂ = ⟪Ω,f x a Ω⟫_ℂ * ⟪Ω,f y b Ω⟫_ℂ)
    (hn : N ≤ (sitesJoin P V).commutant)
    (hl : ∀ a, π a ∈ (sitesJoin P V).commutant)
    (hx : ∀ a, π a ∈ N.commutant)
    (hv : ∀ a, π (centralElement M ξ a) Ω = ρ (θ a) Ω) :
    MirrorSwaps P Ω V N (testLeft M ξ D η θ W π) (testRight M ξ D η θ W ρ) LocalTest.support := by
  apply matrix_mirror_swaps _ _ _ _ _ _ _ f hf hp hi hn (fun _ _ => hl _) (fun _ _ => hx _)
    _ (fun j _ => hv j.elem)
  · intro x _ y _ hxy
    apply flip_test M ξ D η θ W π ρ d f hd hs t he x y hxy
    intro b hb
    rw [hρ]
    have hc (i k l m) : Commute (siteUnit (f x) i k) (siteUnit (f y) l m) :=
      mem_commutant_iff.mp (hp y x hxy.symm ((hf y _).mpr ⟨_,rfl⟩)) _ ((hf x _).mpr ⟨_,rfl⟩)
    exact opposite_flip D ψ hm (d x) (d y) (f x) (f y) (fun i k => (he x i k).1)
      (fun i k => (he y i k).1) (hψ x) (hψ y) hc _ hb
  · intro j
    unfold testRight
    rw [hρ]
    exact hr _ _ j.local_mem

end
end Entropy
