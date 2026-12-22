import Entropy.Matrix.ModuleVariationalRealization
import Entropy.Matrix.BlockJoins
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype ι] (B : VonNeumannAlgebra H) (V : ι → H →L[ℂ] K)
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem module_frame_representation (hb : representationCommutant π = B)
    (hv : ∀ z, ∑ i, V i ((V i).adjoint z) = z)
    (hc : ∀ i j, (V i).adjoint.comp (V j) ∈ B) :
    ∃ ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K), normalClosure ρ = frameAction B V ∧
      (∀ x i z, ρ x (V i z) = V i (π x z)) ∧
      ∀ x i z, (V i).adjoint (ρ x z) = π x ((V i).adjoint z) := by
  have hp (x : T) : π x ∈ B.commutant := by
    rw [← hb]
    exact normalClosure_contains π x
  choose f hm hl hr using fun x => module_action_exists B V hv hc _ (hp x)
  have extV (x y : K →L[ℂ] K) (he : ∀ i z, x (V i z) = y (V i z)) : x = y := by
    ext z
    rw [← hv z,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => he i _
  let ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := f
      map_one' := extV _ _ (by intros; rw [hl,map_one]; rfl)
      map_zero' := extV _ _ (by intros; rw [hl,map_zero,ContinuousLinearMap.zero_apply,map_zero]; rfl)
      map_add' := fun x y => extV _ _ (by
        intros; rw [hl,map_add,ContinuousLinearMap.add_apply,map_add,ContinuousLinearMap.add_apply,hl,hl])
      map_mul' := fun x y => extV _ _ (by
        intros; rw [hl,map_mul,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hl,hl])
      commutes' := fun c => extV _ _ (by
        intros
        rw [hl,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,map_one,
          ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul]
        rfl)
      map_star' := fun x => extV _ _ (by
        intro i z
        apply ext_inner_right ℂ
        intro w
        rw [hl,map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_right (V i),
          ← ContinuousLinearMap.adjoint_inner_right (V i),ContinuousLinearMap.adjoint_inner_left,hr]) }
  refine ⟨ρ,?_,hl,hr⟩
  have he : representationCommutant ρ = (frameAction B V).commutant := by
    apply le_antisymm
    · intro y hy
      have h (i j) : frameEntry V i j y ∈ B := by
        rw [← hb,commutant_iff]
        intro x
        ext z
        change π x ((V i).adjoint (y (V j z))) = (V i).adjoint (y (V j (π x z)))
        rw [← hr,← hl]
        exact congrArg (V i).adjoint (DFunLike.congr_fun ((commutant_iff ρ _).mp hy x) (V j z))
      rw [← module_frame_expansion V hv y]
      exact (frameAction B V).commutant.sum_mem fun i _ =>
        (frameAction B V).commutant.sum_mem fun j _ => module_block_mem B V _ (h i j) i j
    intro y hy
    exact (commutant_iff ρ _).mpr fun x => mem_commutant_iff.mp hy _ (hm x)
  rw [normalClosure,he,commutant_commutant]
end
end Entropy
