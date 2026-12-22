import Entropy.Matrix.ProductPhase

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

theorem frame_extend (hu : eigenFrame M ξ t) (hx : x ≠ 0) :
    ∃ u : homogeneousSpace M ξ t, x*u.val ≠ 0 := by
  obtain ⟨n,u,h,e⟩ := hu
  by_contra! hh
  apply hx
  calc
    x = x*∑ i, u i*star (u i) := by rw [e,mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [← mul_assoc,show x*u i = 0 from hh ⟨u i,h i⟩,zero_mul]

theorem lift_nonzero (L : HomogeneousLift M ξ N η θ t)
    (u : homogeneousSpace M ξ t) (hu : u.val ≠ 0) : (L.T u).val ≠ 0 := by
  intro e
  have h : L.T u = 0 := Subtype.ext e
  exact hu (congrArg Subtype.val (L.T.map_eq_zero_iff.mp h))

theorem phase_reindex [Nontrivial K] {r : ℝ}
    (hf : ∀ a ∈ stateCentralizer N η, a ∈ (stateCentralizer N η).commutant →
      ∃ c : ℂ, a = c • (1 : K →L[ℂ] K))
    (L : HomogeneousLift M ξ N η θ t) (U : HomogeneousLift M ξ N η θ s)
    (V : HomogeneousLift M ξ N η θ r) (he : r = t*s)
    (ht : t ≠ 0) (hs : s ≠ 0) (hu : eigenFrame M ξ t) (hv : eigenFrame M ξ s) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (u : homogeneousSpace M ξ t) (v : homogeneousSpace M ξ s) (w : homogeneousSpace M ξ r), w.val = u.val*v.val →
      (L.T u).val*(U.T v).val = c • (V.T w).val := by
  subst r
  obtain ⟨c,hc,h⟩ := product_phase L U V hf ht hs hu hv
  refine ⟨c,hc,fun u v w hw => ?_⟩
  rw [show w = eigenPair u v from Subtype.ext hw,h]

variable {G : Type} [Group G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))

def liftMultiplication (a : G → G → ℂ) : Prop :=
  ∀ g h (u : homogeneousSpace M ξ (d g)) (v : homogeneousSpace M ξ (d h))
    (w : homogeneousSpace M ξ (d (g*h))), w.val = u.val*v.val →
      ((L g).T u).val*((L h).T v).val = a g h • ((L (g*h)).T w).val

def pairAt (g h : G) (u : homogeneousSpace M ξ (d g)) (v : homogeneousSpace M ξ (d h)) :
    homogeneousSpace M ξ (d (g*h)) :=
  ⟨u.val*v.val,by rw [map_mul]; exact (eigenPair u v).property⟩

theorem lift_reindex {g h : G} (e : g = h)
    (u : homogeneousSpace M ξ (d g)) (v : homogeneousSpace M ξ (d h))
    (hu : u.val = v.val) : ((L g).T u).val = ((L h).T v).val := by
  subst h
  rw [show u = v from Subtype.ext hu]

theorem lift_cocycle [Nontrivial H] (hf : ∀ g, eigenFrame M ξ (d g))
    {a : G → G → ℂ} (ha : liftMultiplication d L a) (g h k : G) :
    a g h*a (g*h) k = a h k*a g (h*k) := by
  obtain ⟨u,hu⟩ := frame_extend (hf g) (one_ne_zero : (1 : H →L[ℂ] H) ≠ 0)
  rw [one_mul] at hu
  obtain ⟨v,hv⟩ := frame_extend (hf h) hu
  obtain ⟨w,hw⟩ := frame_extend (hf k) hv
  let p := pairAt d g h u v
  let q := pairAt d h k v w
  let b := pairAt d (g*h) k p w
  let c := pairAt d g (h*k) u q
  have e := lift_reindex d L (mul_assoc g h k) b c (mul_assoc u.val v.val w.val)
  apply smul_left_injective ℂ (lift_nonzero (L (g*h*k)) b hw)
  have eq := mul_assoc ((L g).T u).val ((L h).T v).val ((L k).T w).val
  rw [ha g h u v p rfl,ha h k v w q rfl,smul_mul_assoc,mul_smul_comm,
    ha (g*h) k p w b rfl,ha g (h*k) u q c rfl,← e,smul_smul,smul_smul] at eq
  exact eq

theorem phase_system [Nontrivial H] [Nontrivial K]
    (hf : ∀ a ∈ stateCentralizer N η, a ∈ (stateCentralizer N η).commutant →
      ∃ c : ℂ, a = c • (1 : K →L[ℂ] K))
    (hu : ∀ g, eigenFrame M ξ (d g)) :
    ∃ a : G → G → ℂ, (∀ g h, ‖a g h‖ = 1) ∧ liftMultiplication d L a ∧
      ∀ g h k, a g h*a (g*h) k = a h k*a g (h*k) := by
  have hn (g : G) : d g ≠ 0 := (Group.isUnit g).map d |>.ne_zero
  choose a ha hb using fun g h => phase_reindex hf (L g) (L h) (L (g*h)) (map_mul d g h)
    (hn g) (hn h) (hu g) (hu h)
  exact ⟨a,ha,hb,lift_cocycle d L hu hb⟩

end
end Entropy
