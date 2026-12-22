import Entropy.Matrix.CircleSplit
import Entropy.Matrix.MatchedCocycle

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

theorem phase_rotate (L : HomogeneousLift M ξ N η θ t) (c : Circle) :
    ∃ U : HomogeneousLift M ξ N η θ t, ∀ x, (U.T x).val = (c : ℂ) • (L.T x).val := by
  have hn : (c : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)
  have h : star (c : ℂ)*(c : ℂ) = 1 := by
    change (starRingEnd ℂ) (c : ℂ)*(c : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have h' := (mul_comm (c : ℂ) (star (c : ℂ))).trans h
  let T := L.T.trans (LinearEquiv.smulOfNeZero ℂ _ (c : ℂ) hn)
  have e (x) : (T x).val = (c : ℂ) • (L.T x).val := rfl
  refine ⟨⟨T,?_,?_⟩,e⟩
  · intro u v
    simp only [e,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,h,h',one_smul]
    exact L.inner u v
  · intro a b x y hy
    rw [e,e,L.bimodule a b x y hy,mul_smul_comm,smul_mul_assoc]

variable {G : Type} [CommGroup G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))

theorem untwist_lifts {a : G → G → ℂ} (hn : ∀ g h, ‖a g h‖ = 1)
    (hm : liftMultiplication d L a)
    (ha : ∀ g h k, a g h*a (g*h) k = a h k*a g (h*k))
    (hs : ∀ g h, a g h = a h g) :
    ∃ U : ∀ g, HomogeneousLift M ξ N η θ (d g), liftMultiplication d U (fun _ _ => 1) := by
  let P : SymmetricPhase G :=
    ⟨fun g h => ⟨a g h,mem_sphere_zero_iff_norm.mpr (hn g h)⟩,
      fun g h k => Subtype.ext (ha g h k),fun g h => Subtype.ext (hs g h)⟩
  obtain ⟨c,hc⟩ := P.split_phase
  choose U e using fun g => phase_rotate (L g) (c g)
  refine ⟨U,?_⟩
  intro g h u v w hw
  have eq : (c (g*h) : ℂ) = a g h*(c g : ℂ)*(c h : ℂ) := by
    rw [hc,Circle.coe_mul,Circle.coe_mul]
  rw [e,e,e,one_smul,eq,smul_mul_assoc,mul_smul_comm,hm g h u v w hw,smul_smul,smul_smul]
  congr 1
  ac_rfl

end
end Entropy
