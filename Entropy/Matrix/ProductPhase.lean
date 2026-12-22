import Entropy.Matrix.LiftFrame
import Entropy.Matrix.FramePhase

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

variable (L : HomogeneousLift M ξ N η θ t) (U : HomogeneousLift M ξ N η θ s)
  (V : HomogeneousLift M ξ N η θ (t*s))

theorem lift_product_middle (u u' : homogeneousSpace M ξ t) (v v' : homogeneousSpace M ξ s)
    (b : K →L[ℂ] K) (hb : b ∈ stateCentralizer N η) :
    star ((L.T u).val*(U.T v).val)*b*((L.T u').val*(U.T v').val) =
      star (V.T (eigenPair u v)).val*b*(V.T (eigenPair u' v')).val := by
  obtain ⟨a,ha⟩ := θ.surjective ⟨b,hb⟩
  change θ a = ⟨b,hb⟩ at ha
  obtain ⟨w,hw,hw'⟩ := L.middle u u' a
  have h := U.middle v v' w
  have h' := V.middle (eigenPair u v) (eigenPair u' v') a
  rw [← hw,← hw',ha] at h
  rw [ha] at h'
  simp only [eigenPair,star_mul,mul_assoc] at h h' ⊢
  exact graph_unique _ _ θ h h'

variable [Nontrivial K]
  (hf : ∀ a ∈ stateCentralizer N η, a ∈ (stateCentralizer N η).commutant →
    ∃ c : ℂ, a = c • (1 : K →L[ℂ] K))

include hf in
theorem lift_phase (W : HomogeneousLift M ξ N η θ t)
    (ht : t ≠ 0) (hu : eigenFrame M ξ t) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u, (L.T u).val = c • (W.T u).val := by
  obtain ⟨n,x,hx,he⟩ := hu
  let X : Fin n → homogeneousSpace M ξ t := fun i => ⟨x i,hx i⟩
  refine frame_phase N η hf ht (fun u => (L.T u).val) (fun u => (W.T u).val)
    X (fun u => (L.T u).property) (fun u => (W.T u).property)
    (L.frame X he) (W.frame X he) ?_
  intro i j b hb
  obtain ⟨a,ha⟩ := θ.surjective ⟨b,hb⟩
  change θ a = ⟨b,hb⟩ at ha
  have h := graph_unique _ _ θ (L.middle i j a) (W.middle i j a)
  rw [ha] at h
  exact h

include hf in
theorem product_phase (ht : t ≠ 0) (hs : s ≠ 0)
    (hu : eigenFrame M ξ t) (hv : eigenFrame M ξ s) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u v, (L.T u).val*(U.T v).val = c • (V.T (eigenPair u v)).val := by
  obtain ⟨n,x,hx,he⟩ := hu
  obtain ⟨m,y,hy,hd⟩ := hv
  let X : Fin n → homogeneousSpace M ξ t := fun i => ⟨x i,hx i⟩
  let Y : Fin m → homogeneousSpace M ξ s := fun j => ⟨y j,hy j⟩
  let k : Fin n × Fin m → homogeneousSpace M ξ t × homogeneousSpace M ξ s :=
    fun p => (X p.1,Y p.2)
  obtain ⟨c,hc,h⟩ := frame_phase N η hf (mul_ne_zero ht hs)
    (fun p : homogeneousSpace M ξ t × homogeneousSpace M ξ s =>
      (L.T p.1).val*(U.T p.2).val)
    (fun p => (V.T (eigenPair p.1 p.2)).val) k
    (fun p => (eigenPair (L.T p.1) (U.T p.2)).property)
    (fun p => (V.T (eigenPair p.1 p.2)).property)
    (frame_product _ _ (L.frame X he) (U.frame Y hd))
    (V.frame (fun p : Fin n × Fin m => eigenPair (X p.1) (Y p.2)) (frame_product x y he hd))
    (fun i j => lift_product_middle L U V i.1 j.1 i.2 j.2)
  exact ⟨c,hc,fun u v => h (u,v)⟩

end
end Entropy
