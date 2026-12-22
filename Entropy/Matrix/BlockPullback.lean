import Entropy.Matrix.VectorPreimage
import Entropy.Matrix.TailCompression
import Entropy.Matrix.PullbackCorner

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K) (η : K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
  {I : Type} [Fintype I] [DecidableEq I]
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))

theorem block_pullback (hφ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (hd : oppositeCyclic N η) (A D : VonNeumannAlgebra K)
    (hf : representsFactor A f) (hc : A ≤ D.commutant) (hj : A ⊔ D = N)
    (he : ∀ i j, ∃ s, stateEigen N η s (siteUnit f i j)) :
    ∃ (B : VonNeumannAlgebra H) (p : I → M.toStarSubalgebra),
      B ≤ M ∧ (∀ a : M.toStarSubalgebra, a.val ∈ B → (θ a).val ∈ D) ∧
      (∀ i, (θ (p i)).val = siteUnit f i i) ∧
      (∀ i, ∀ a ∈ M, ∃ b ∈ B, (p i).val*a*(p i).val = (p i).val*b) := by
  let C := stateCentralizer N η ⊓ D
  let π := (stateCentralizer N η).toStarSubalgebra.subtype.comp
    (StarAlgHomClass.toStarAlgHom (R := ℂ) θ)
  obtain ⟨B,hB,hb⟩ := vector_preimage M ξ N C η π (fun a => (θ a).property)
    hφ hd inf_le_left
  have hdiag (i : I) : siteUnit f i i ∈ stateCentralizer N η := by
    obtain ⟨s,hs⟩ := he i i
    have h := homogeneous_conjugation N η hs (stateCentralizer N η).one_mem
    simpa only [mul_one,site_unit_star,site_unit_mul,if_pos rfl] using h
  let p := fun i => θ.symm ⟨_,hdiag i⟩
  have hp (i) : (θ (p i)).val = siteUnit f i i := by unfold p; rw [θ.apply_symm_apply]
  refine ⟨B,p,hB,fun a ha => (show C ≤ D from inf_le_right) ((hb a).mp ha),hp,?_⟩
  intro i
  apply pullback_corner M B _ C θ hb inf_le_left (p i)
  intro a ha
  rw [hp]
  have hm := ((stateCentralizer_iff N η _).mp ha).1
  rw [← hj] at hm
  have hz : siteEntry f i i a ∈ stateCentralizer N η := by
    apply (stateCentralizer N η).toStarSubalgebra.sum_mem
    intro k _
    obtain ⟨s,hs⟩ := he k i
    rw [← site_unit_star f k i]
    exact homogeneous_conjugation _ η hs ha
  exact ⟨_,vn_inf_mem hz (entry_mem_conditioning f hf hc i i a hm),
    (site_entry_left f i i i i a).symm⟩

end
end Entropy
