import Entropy.Matrix.GradientEntry
import Entropy.Matrix.SumEigenbasis
import Entropy.Matrix.StateMatrix

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open scoped ComplexOrder
open Unitary
variable [Nonempty I] (v : H) (hv : ‖v‖ = 1)

def vectorDensity (hv : ‖v‖ = 1) : Density I where
  matrix := stateMatrix ((vecForm v).comp f.toLinearMap)
  positive := by
    obtain ⟨z,hz⟩ := marginal_root f v
    have he : stateMatrix ((vecForm v).comp f.toLinearMap) = (star z * z)ᵀ := by
      ext i j
      exact (hz j i).symm
    rw [he]
    exact (posSemidef_conjTranspose_mul_self z).transpose
  normalized := by
    have he := state_matrix_trace ((vecForm v).comp f.toLinearMap) 1
    rw [mul_one] at he
    rw [← he]
    change vecForm v (f 1) = 1
    rw [map_one,vecForm_one v hv]

def rechart (e : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ) :=
  f.comp (e : Matrix I I ℂ →⋆ₐ[ℂ] Matrix I I ℂ)

include hf in
omit [Nonempty I] in
theorem rechart_factor (e : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix I I ℂ) :
    representsFactor A (rechart f e) := by
  intro x
  rw [hf]
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨e.symm X,by simp [rechart]⟩
  · rintro ⟨X,rfl⟩
    exact ⟨e X,rfl⟩

set_option maxHeartbeats 750000 in
theorem rotated_unit (i j : I) :
    vecForm v (siteUnit (rechart f (conjStarAlgAut ℂ _ (eigenRotation
      (vectorDensity f v hv))).symm) i j) =
      if i = j then (weights (vectorDensity f v hv) i : ℂ) else 0 := by
  let D := vectorDensity f v hv
  let e := conjStarAlgAut ℂ (Matrix I I ℂ) (eigenRotation D)
  let X := e.symm (single i j 1)
  have he : vecForm v (f X) = (D.matrix * X).trace :=
    state_matrix_trace ((vecForm v).comp f.toLinearMap) X
  change vecForm v (f X) = _
  rw [he,eigen_state]
  change (∑ k, (weights D k : ℂ) * e (e.symm (single i j 1)) k k) = _
  rw [e.apply_symm_apply]
  by_cases hij : i = j
  · subst j
    simp [single_apply,D]
  · simp [single_apply,hij,Ne.symm hij,ite_and]

end
end Entropy
