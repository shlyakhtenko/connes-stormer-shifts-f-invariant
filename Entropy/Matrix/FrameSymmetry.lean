import Entropy.Matrix.LiftTranslate
import Entropy.Matrix.PhaseSymmetry
import Entropy.Matrix.FrameMass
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


include ha hm hφ in
theorem frame_symmetry {J : Type} {l : Filter J} [l.NeBot]
    (g h : G) (hg : 0 < d g) (hh : 0 < d h)
    (hu : eigenFrame M ξ (d g)) (hv : eigenFrame M ξ (d h))
    (hξ : ξ ≠ 0)
    (σ : J → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : J → homogeneousSpace M ξ (d h) → homogeneousSpace M ξ (d h))
    (hσ : ∀ j y, (v j y).val = σ j y.val)
    (hc : ∀ (u : homogeneousSpace M ξ (d g)) y,
      Tendsto (fun i => ‖(u.val*(v i y).val-(v i y).val*u.val) ξ‖) l (nhds 0))
    (hk : ∀ u y, Tendsto (fun i => ‖(((L g).T u).val*((L h).T (v i y)).val-
      ((L h).T (v i y)).val*((L g).T u).val) η‖) l (nhds 0)) : a g h = a h g := by
  by_contra hne
  obtain ⟨n,x,hx,ex⟩ := hu
  obtain ⟨m,y,hy,ey⟩ := hv
  let X : Fin n → homogeneousSpace M ξ (d g) := fun i => ⟨x i,hx i⟩
  let Y : Fin m → homogeneousSpace M ξ (d h) := fun j => ⟨y j,hy j⟩
  have he (k : J) : ∑ j, (v k (Y j)).val*star (v k (Y j)).val = 1 := by
    simp only [hσ,Y,← map_star,← map_mul,← map_sum,ey,map_one]
  apply hξ
  apply frame_mass_limit (l := l)
    (fun k (p : Fin n × Fin m) => x p.1*(v k (Y p.2)).val)
    (fun k => frame_product x _ ex (he k))
  rintro ⟨i,j⟩
  have b := phase_product_zero d L ha hm hφ g h hne (X i) (fun k => v k (Y j))
    (hc (X i) (Y j)) (hk (X i) (Y j))
  have c := b.const_mul (Real.sqrt (d g*d h))
  rw [mul_zero] at c
  have e (k : J) := eigen_star_norm M ξ (mul_pos hg hh)
    (eigen_multiply M ξ (hx i) (s := d h) (y := (v k (Y j)).val) (v k (Y j)).property)
  simp only [e]
  exact c

end
end Entropy
