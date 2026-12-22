import Entropy.Matrix.ModuleVariationalLift
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (B : VonNeumannAlgebra H) (V : ι → H →L[ℂ] K)

def frameAction := operatorsCommutant {z | ∃ i j, ∃ x ∈ B, z = frameBlock V i j x}

theorem module_block_mem (x : H →L[ℂ] H) (hx : x ∈ B) (i j : ι) :
    frameBlock V i j x ∈ (frameAction B V).commutant :=
  subset_generatedVN _ ⟨i,j,x,hx,rfl⟩

variable (o : ι) (ho : ∀ z, (V o).adjoint (V o z) = z)

include ho in
theorem module_action_extract (y : K →L[ℂ] K) (hy : y ∈ frameAction B V) :
    ∃ x ∈ B.commutant, (∀ i z, y (V i z) = V i (x z)) ∧
      ∀ i z, (V i).adjoint (y z) = x ((V i).adjoint z) := by
  let x := frameEntry V o o y
  have hc (i j : ι) (b : H →L[ℂ] H) (hb : b ∈ B) (z : K) :
      y (V i (b ((V j).adjoint z))) = V i (b ((V j).adjoint (y z))) :=
    DFunLike.congr_fun (mem_commutant_iff.mp (module_block_mem B V b hb i j) _ hy) z
  have hl (i : ι) (z : H) : y (V i z) = V i (x z) := by
    simpa only [ho,ContinuousLinearMap.one_apply] using hc i o 1 B.one_mem (V o z)
  have hr (i : ι) (z : K) : (V i).adjoint (y z) = x ((V i).adjoint z) := by
    have h := hc o i 1 B.one_mem z
    rw [ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,hl] at h
    exact (ho _).symm.trans ((congrArg (V o).adjoint h.symm).trans (ho _))
  refine ⟨x,mem_commutant_iff.mpr ?_,hl,hr⟩
  intro b hb
  apply ContinuousLinearMap.ext
  intro z
  have h := hc o o b hb (V o z)
  rw [ho,hl,hr,ho] at h
  exact (ho _).symm.trans ((congrArg (V o).adjoint h.symm).trans (ho _))

theorem module_action_mem {y : K →L[ℂ] K} {x : H →L[ℂ] H}
    (hx : x ∈ B.commutant) (hl : ∀ i z, y (V i z) = V i (x z))
    (hr : ∀ i z, (V i).adjoint (y z) = x ((V i).adjoint z)) : y ∈ frameAction B V := by
  have h (i j) (b : H →L[ℂ] H) (hb : b ∈ B) :
      frameBlock V i j b * y = y * frameBlock V i j b := by
    apply ContinuousLinearMap.ext
    intro z
    change V i (b ((V j).adjoint (y z))) = y (V i (b ((V j).adjoint z)))
    rw [hr,hl,← ContinuousLinearMap.mul_apply,mem_commutant_iff.mp hx b hb]
    rfl
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  rintro _ ⟨i,j,b,hb,rfl⟩
  refine ⟨h i j b hb,?_⟩
  have hs : star (frameBlock V i j b) = frameBlock V j i (star b) := by
    simp only [frameBlock,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
    rfl
  rw [hs]
  exact h _ _ _ (B.toStarSubalgebra.star_mem' hb)

variable [Fintype ι] (hv : ∀ z, ∑ i, V i ((V i).adjoint z) = z)
  (hcomm : ∀ i j, (V i).adjoint.comp (V j) ∈ B)

include hv hcomm in
theorem module_action_exists (x : H →L[ℂ] H) (hx : x ∈ B.commutant) :
    ∃ y ∈ frameAction B V, (∀ i z, y (V i z) = V i (x z)) ∧
      ∀ i z, (V i).adjoint (y z) = x ((V i).adjoint z) := by
  let y := ∑ i, frameBlock V i i x
  have h (i j) (z : H) : (V i).adjoint (V j (x z)) = x ((V i).adjoint (V j z)) :=
    DFunLike.congr_fun (mem_commutant_iff.mp hx _ (hcomm i j)) z
  have hl (i) (z) : y (V i z) = V i (x z) := by
    simp only [y,ContinuousLinearMap.sum_apply,frameBlock,ContinuousLinearMap.comp_apply,← h,hv]
  have hr (i) (z) : (V i).adjoint (y z) = x ((V i).adjoint z) := by
    simp only [y,ContinuousLinearMap.sum_apply,frameBlock,ContinuousLinearMap.comp_apply,map_sum,h]
    rw [← map_sum,← map_sum,hv]
  exact ⟨y,module_action_mem B V hx hl hr,hl,hr⟩

include hv hcomm in
theorem module_action_entry (y : K →L[ℂ] K) (hy : y ∈ (frameAction B V).commutant) (i j : ι) :
    frameEntry V i j y ∈ B := by
  rw [← commutant_commutant B,mem_commutant_iff]
  intro x hx
  obtain ⟨a,ha,hl,hr⟩ := module_action_exists B V hv hcomm x hx
  apply ContinuousLinearMap.ext
  intro z
  change x ((V i).adjoint (y (V j z))) = (V i).adjoint (y (V j (x z)))
  rw [← hr,← hl,← ContinuousLinearMap.mul_apply,mem_commutant_iff.mp hy _ ha]
  rfl
end
end Entropy
