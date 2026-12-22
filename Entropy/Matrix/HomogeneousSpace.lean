import Entropy.Matrix.WordMap
import Entropy.Matrix.MatchedSandwich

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

def homogeneousSpace (t : ℝ) : Submodule ℂ (H →L[ℂ] H) where
  carrier := {a | stateEigen M ξ t a}
  zero_mem' := ⟨M.zero_mem,by intros; simp⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨M.add_mem ha.1 hb.1,fun z hz => by
      rw [add_mul,mul_add,map_add,map_add,ha.2 z hz,hb.2 z hz,mul_add]⟩
  smul_mem' := by
    intro r a ha
    refine ⟨M.toStarSubalgebra.smul_mem ha.1 r,fun z hz => ?_⟩
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,ha.2 z hz,smul_eq_mul,smul_eq_mul]
    ring

theorem wordPair.homogeneous {v a : H →L[ℂ] H} {w b : K →L[ℂ] K}
    (hv : stateEigen M ξ t v) (hw : stateEigen N η t w)
    (h : wordPair _ _ θ v w a b) :
    a ∈ homogeneousSpace M ξ t ∧ b ∈ homogeneousSpace N η t := by
  induction h with
  | term x y => exact ⟨eigen_corner M ξ hv x.property y.property,
      eigen_corner N η hw (θ x).property (θ y).property⟩
  | add _ _ hx hy => exact ⟨Submodule.add_mem _ hx.1 hy.1,Submodule.add_mem _ hx.2 hy.2⟩

def finiteCover (M : VonNeumannAlgebra H) (v : H →L[ℂ] H) :=
  ∃ (n : ℕ) (a : Fin n → M.toStarSubalgebra), ∑ i, (a i).val*(v*star v)*star (a i).val = 1

theorem homogeneous_word {v : H →L[ℂ] H} (w : K →L[ℂ] K)
    (ht : t ≠ 0) (hv : stateEigen M ξ t v)
    (hf : finiteCover (stateCentralizer M ξ) v) (hx : stateEigen M ξ t x) :
    ∃ y, wordPair _ _ θ v w x y := by
  obtain ⟨n,a,ha⟩ := hf
  have hm (i : Fin n) : star v*star (a i).val*x ∈ stateCentralizer M ξ := by
    have he := eigen_corner M ξ hx ((stateCentralizer M ξ).toStarSubalgebra.star_mem'
      (a i).property) (stateCentralizer M ξ).one_mem
    rw [mul_one] at he
    rw [mul_assoc]
    exact (eigen_cross M ξ ht hv he).1
  have hs (s : Finset (Fin n)) :
      ∃ y, wordPair _ _ θ v w (∑ i ∈ s, (a i).val*(v*star v)*star (a i).val*x) y := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨0,wordPair.zero _ _ θ v w⟩
    | @insert i s hi ih =>
      obtain ⟨y,hy⟩ := ih
      have h := wordPair.term (θ := θ) (v := v) (w := w) (a i) ⟨_,hm i⟩
      rw [Finset.sum_insert hi]
      simpa only [mul_assoc] using
        (show ∃ z, wordPair _ _ θ v w ((a i).val*v*(star v*star (a i).val*x) +
          ∑ i ∈ s, (a i).val*(v*star v)*star (a i).val*x) z from ⟨_,h.add hy⟩)
  specialize hs Finset.univ
  rw [← Finset.sum_mul,ha,one_mul] at hs
  exact hs

end
end Entropy
