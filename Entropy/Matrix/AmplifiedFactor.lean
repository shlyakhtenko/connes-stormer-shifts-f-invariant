import Entropy.Matrix.AmplifiedAlgebra
import Entropy.Matrix.CyclicSupport
namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι : Type) [Fintype ι] [DecidableEq ι] (B : VonNeumannAlgebra H)
local notation "E" => PiLp 2 (fun _ : ι => H)

def amplifyHom : (H →L[ℂ] H) →⋆ₐ[ℂ] (E →L[ℂ] E) where
  toFun := amplify
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]; rfl
  map_star' a := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [amplify_inner,star_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

variable [Nonempty ι] {A N : VonNeumannAlgebra H} {I : Type} [Fintype I] [DecidableEq I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor A f)

include hf in
theorem amplified_factor :
    representsFactor (amplifiedAlgebra ι A) ((amplifyHom ι).comp f) := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := amplified_rep ι A hx
    obtain ⟨X,rfl⟩ := (hf _).mp ha
    exact ⟨X,rfl⟩
  rintro ⟨X,rfl⟩
  exact amplified_mem ι A ((hf _).mpr ⟨X,rfl⟩)

theorem amplified_commutant (h : A ≤ N.commutant) :
    amplifiedAlgebra ι A ≤ (amplifiedAlgebra ι N).commutant := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := amplified_rep ι A hx
  apply mem_commutant_iff.mpr
  intro y hy
  obtain ⟨b,hb,rfl⟩ := amplified_rep ι N hy
  exact congrArg (amplifyHom ι (H := H)) (mem_commutant_iff.mp (h ha) b hb)

include hf in
theorem amplified_join (h : A ≤ N.commutant) :
    amplifiedAlgebra ι (A ⊔ N) = amplifiedAlgebra ι A ⊔ amplifiedAlgebra ι N := by
  refine le_antisymm ?_ (sup_le (amplified_mono ι _ le_sup_left)
    (amplified_mono ι _ le_sup_right))
  intro x hx
  obtain ⟨a,ha,rfl⟩ := amplified_rep ι _ hx
  let U := amplifiedAlgebra ι A ⊔ amplifiedAlgebra ι N
  change amplifyHom (H := H) ι a ∈ U
  rw [← site_reconstruct f a,map_sum]
  apply U.toStarSubalgebra.sum_mem
  intro i _
  rw [map_sum]
  apply U.toStarSubalgebra.sum_mem
  intro k _
  rw [map_mul]
  exact U.mul_mem ((show amplifiedAlgebra ι A ≤ U from le_sup_left)
    (amplified_mem ι A (unit_mem_factor f hf i k)))
    ((show amplifiedAlgebra ι N ≤ U from le_sup_right)
      (amplified_mem ι N (entry_mem_conditioning f hf h i k a ha)))
end
end Entropy
