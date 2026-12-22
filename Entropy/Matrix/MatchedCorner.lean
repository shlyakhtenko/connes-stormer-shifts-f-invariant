import Entropy.Matrix.PulledPartition
import Entropy.Matrix.CornerTransport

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

def matchedCorner (t : ℝ) : Prop :=
  ∃ (p q : (stateCentralizer M ξ).toStarSubalgebra) (v : H →L[ℂ] H) (w : K →L[ℂ] K),
    stateEigen M ξ t v ∧ v ≠ 0 ∧ star v*v = p.val ∧ v*star v = q.val ∧
    stateEigen N η t w ∧ w ≠ 0 ∧ star w*w = (θ p).val ∧ w*star w = (θ q).val ∧
    p*p = p ∧ q*q = q ∧
    ∀ a : (stateCentralizer M ξ).toStarSubalgebra, p*a*p = a →
      ∃ y : (stateCentralizer M ξ).toStarSubalgebra, v*a.val*star v = y.val ∧
        w*(θ a).val*star w = (θ y).val

theorem finish_corner {I : Type} [Fintype I] [DecidableEq I]
    (hφ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (A D : VonNeumannAlgebra K) (f : Matrix I I ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : representsFactor A f) (hc : A ≤ D.commutant)
    (hb : B ≤ stateCentralizer M ξ)
    (hD : ∀ a : (stateCentralizer M ξ).toStarSubalgebra, a.val ∈ B → (θ a).val ∈ D)
    (p : I → (stateCentralizer M ξ).toStarSubalgebra)
    (hp : ∀ i, (θ (p i)).val = siteUnit f i i)
    (i j : I) (he : ∃ s, stateEigen N η s (siteUnit f i j))
    (hcomp : ∀ a ∈ stateCentralizer M ξ, ∃ b ∈ B, (p j).val*a*(p j).val = (p j).val*b)
    (v : H →L[ℂ] H) (hv : stateEigen M ξ t v) (hn : v ≠ 0)
    (hl : star v*v = (p j).val) (hr : v*star v = (p i).val)
    (ht : vecForm ξ (p i).val = (t:ℂ) * vecForm ξ (p j).val)
    (ha : ∀ b ∈ B, v*((p j).val*b)*star v = (p i).val*b) :
    matchedCorner M ξ N η θ t := by
  obtain ⟨s,hs⟩ := he
  have hne : vecForm η (siteUnit f j j) ≠ 0 := by
    rw [← hp,hφ,← hl]
    intro hz
    change ⟪ξ,(star v*v) ξ⟫_ℂ = 0 at hz
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,inner_self_eq_zero] at hz
    exact hn (hsep v hv.1 hz)
  have hweight : vecForm η (siteUnit f i i) = (t:ℂ) * vecForm η (siteUnit f j j) := by
    rw [← hp,← hp,hφ,hφ,ht]
  obtain ⟨hw,h₁,h₂,hact⟩ := matched_unit N η f i j hs hne hweight
  have hid (k) : p k*p k = p k := by
    apply θ.injective
    rw [map_mul]
    apply Subtype.ext
    change (θ (p k)).val*(θ (p k)).val = (θ (p k)).val
    rw [hp,site_unit_mul,if_pos rfl]
  refine ⟨p j,p i,v,siteUnit f i j,hv,hn,hl,hr,hw,?_,h₁.trans (hp j).symm,
    h₂.trans (hp i).symm,hid j,hid i,?_⟩
  · intro hz
    apply hne
    rw [← h₁,hz,mul_zero,map_zero]
  apply corner_transport _ B _ (StarAlgHomClass.toStarAlgHom (R := ℂ) θ)
    (p j) (p i) v (siteUnit f i j) hb hcomp ha
  intro a h
  change siteUnit f i j*((θ (p j)).val*(θ a).val)*star (siteUnit f i j) =
    (θ (p i)).val*(θ a).val
  rw [hp,hp]
  apply hact
  rw [site_unit_star]
  exact mem_commutant_iff.mp (hc (unit_mem_factor f hf j i)) _ (hD a h)

end
end Entropy
