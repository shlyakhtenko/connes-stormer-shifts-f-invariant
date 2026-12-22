import Entropy.Matrix.StateMatrix
import Entropy.Matrix.SumShiftValue

namespace Entropy
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 650000
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (d : κ → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
  (φ : (sumAlgebra d).carrier →ₚ[ℂ] ℂ) (h1 : φ 1 = 1)
  (hf : ∀ X, 0 < X → 0 < φ X)

include h1 hf in
theorem sum_state_decomposition :
    ∃ (p : κ → ℝ) (D : ∀ a, Density (d a)),
      (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧ (∀ a, (D a).matrix.PosDef) ∧
      ∀ X, φ X = sumState d p D X := by
  let j := LinearMap.single ℂ (fun a => Matrix (d a) (d a) ℂ)
  let f := fun a => φ.toLinearMap.comp (j a)
  have hs (a) (X : Matrix (d a) (d a) ℂ) : f a (star X) = star (f a X) := by
    change φ (Pi.single a (star X)) = star (φ (Pi.single a X))
    rw [Pi.single_star]
    exact positive_functional_star (M := sumAlgebra d) φ _
  have hp (a) (X : Matrix (d a) (d a) ℂ) (hx : 0 < X) : 0 < f a X :=
    hf (j a X) (Pi.single_pos.mpr hx)
  choose p D hw hd he using fun a => normalized_state_matrix (f a) (hs a) (hp a)
  have eq (X : sumAlgebra d) : φ X = sumState d p D X := by
    calc
      φ X = φ (∑ a, j a (X a)) := congrArg φ (univ_sum_single X).symm
      _ = sumState d p D X := by
        rw [map_sum]
        exact sum_congr rfl (fun a _ => he a (X a))
  refine ⟨p,D,hw,?_,hd,eq⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← h1,eq]
  unfold sumState
  apply sum_congr rfl
  intro a _
  change _ = (p a : ℂ) * ((D a).matrix * 1).trace
  rw [mul_one,(D a).normalized,mul_one]

include h1 hf in
theorem faithful_sum_shift (ι : Type) [DecidableEq ι] [Fintype ι] :
    ∃ (p : κ → ℝ) (D : ∀ a, Density (d a)),
      (∀ a, 0 < p a) ∧ (∑ a, p a = 1) ∧ (∀ a, (D a).matrix.PosDef) ∧
      (∀ X, φ X = sumState d p D X) ∧ SumShiftValues d p D ι := by
  obtain ⟨p,D,hp,ht,hd,he⟩ := sum_state_decomposition d φ h1 hf
  exact ⟨p,D,hp,ht,hd,he,direct_sum_shift_normalized d p D ι hp ht hd⟩

end
end Entropy
