import Entropy.Matrix.LiftTranslate
import Entropy.Matrix.PhaseSymmetry
import Entropy.Matrix.FrameSymmetry
import Entropy.Matrix.UntwistLift
import Entropy.Matrix.PhaseError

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
  {a : G → G → ℂ} (ha : ∀ g h, ‖a g h‖ = 1) (hm : liftMultiplication d L a)
  (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)



def asymptoticAction {J : Type} (l : Filter J) (M : VonNeumannAlgebra H) (ξ : H)
    (U : J → H ≃ₗᵢ[ℂ] H) :=
  ∀ {t r : ℝ} {x y : H →L[ℂ] H}, 0 < t → 0 < r →
    stateEigen M ξ t x → stateEigen M ξ r y →
    Tendsto (fun g => ‖(x*(U g).conjStarAlgEquiv y-(U g).conjStarAlgEquiv y*x) ξ‖)
      l (nhds 0)

variable [Nontrivial K] {J : Type} {l : Filter J} [l.NeBot]
    (hf : ∀ a ∈ stateCentralizer N η, a ∈ (stateCentralizer N η).commutant →
      ∃ c : ℂ, a = c • (1 : K →L[ℂ] K))
    (hp : ∀ g, 0 < d g) (hf₁ : ∀ g, eigenFrame M ξ (d g)) (hξ : ξ ≠ 0)
    (U : J → H ≃ₗᵢ[ℂ] H) (V : J → K ≃ₗᵢ[ℂ] K)
    (hU : ∀ i, U i ξ = ξ) (hV : ∀ i, V i η = η)
    (hn : ∀ i a, a ∈ M ↔ (U i).conjStarAlgEquiv a ∈ M)
    (hn' : ∀ i a, a ∈ N ↔ (V i).conjStarAlgEquiv a ∈ N)
    (he : ∀ i (a : (stateCentralizer M ξ).toStarSubalgebra),
      centralGraph _ _ θ ((U i).conjStarAlgEquiv a.val) ((V i).conjStarAlgEquiv (θ a).val))
    (hα : asymptoticAction l M ξ U) (hβ : asymptoticAction l N η V)

include ha hm hφ hf hp hf₁ hξ hU hV hn hn' he hα hβ in
theorem shift_symmetry (g h : G) : a g h = a h g := by
  refine frame_symmetry d L ha hm hφ (l := l) g h (hp g) (hp h) (hf₁ g) (hf₁ h) hξ
    (fun i => (U i).conjStarAlgEquiv)
    (fun i y => translateEigen (U i) (hU i) (hn i) y) (fun _ _ => rfl) ?_ ?_
  · intro u y
    exact hα (x := u.val) (y := y.val) (hp g) (hp h) u.property y.property
  · intro u y
    apply (hβ (x := ((L g).T u).val) (y := ((L h).T y).val) (hp g) (hp h)
      ((L g).T u).property ((L h).T y).property).congr
    intro i
    obtain ⟨c,hc,hc'⟩ := lift_translate (L h) hf (hp h).ne' (hf₁ h)
      (U i) (V i) (hU i) (hV i) (hn i) (hn' i) (he i)
    rw [hc',mul_smul_comm,smul_mul_assoc,← smul_sub,ContinuousLinearMap.smul_apply,
      norm_smul,hc,one_mul]

include hφ hf hp hξ hU hV hn hn' he hα hβ in
theorem coherent_lifts [Nontrivial H]
    (hs : ∀ b ∈ stateCentralizer M ξ, b ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, b = c • (1 : H →L[ℂ] H))
    (hsep : ∀ b ∈ M, b ξ = 0 → b = 0)
    (h : ∀ g, matchedCorner M ξ N η θ (d g)) :
    ∃ W : ∀ g, HomogeneousLift M ξ N η θ (d g),
      liftMultiplication d W (fun _ _ => 1) := by
  obtain ⟨W,c,hc,hm,hk⟩ := matched_cocycle M ξ N η θ hs hsep d hf h
  exact untwist_lifts d W hc hm hk
    (shift_symmetry d W hc hm hφ hf hp (fun g => matched_frame M ξ N η θ hs hsep (hp g).ne' (h g)) hξ U V hU hV hn hn' he hα hβ)

end
end Entropy
