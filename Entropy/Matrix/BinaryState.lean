import Entropy.Matrix.BinaryRatio
import Entropy.Matrix.SumEigenbasis

namespace Entropy
open Matrix Unitary
open scoped ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def permuteCoordinates (e : Equiv.Perm I) : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ :=
  StarAlgEquiv.ofAlgEquiv (reindexAlgEquiv ℂ ℂ e) (fun _ => by ext; rfl)

theorem matching_spectra (D E : Density I) (e : Equiv.Perm I)
    (hw : ∀ i, weights D i = weights E (e i)) :
    ∃ θ : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ,
      ∀ X, (E.matrix * θ X).trace = (D.matrix * X).trace := by
  let u := conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation D)
  let v := conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation E)
  refine ⟨(u.trans (permuteCoordinates e)).trans v.symm,fun X => ?_⟩
  rw [eigen_state,eigen_state]
  change (∑ i, (weights E i : ℂ) * (v (v.symm (permuteCoordinates e (u X)))) i i) =
    ∑ i, (weights D i : ℂ) * u X i i
  simp only [v.apply_symm_apply]
  rw [← Equiv.sum_comp e (fun i => (weights E i : ℂ) * permuteCoordinates e (u X) i i)]
  apply Finset.sum_congr rfl
  intro i _
  change (weights E (e i) : ℂ) * u X (e.symm (e i)) (e.symm (e i)) = _
  rw [e.symm_apply_apply,hw]

theorem binary_state_equiv (D E : Density (Fin 2)) (hd : D.matrix.PosDef) (he : E.matrix.PosDef)
    (h : ratioGroup D hd = ratioGroup E he) :
    ∃ θ : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ∀ X, (E.matrix * θ X).trace = (D.matrix * X).trace := by
  obtain ⟨e,hw⟩ := binary_weights D E hd he h
  exact matching_spectra D E e hw

end
end Entropy
