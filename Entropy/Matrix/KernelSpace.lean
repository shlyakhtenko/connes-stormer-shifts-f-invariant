import Entropy.Matrix.CouplingKernel

namespace Entropy
open UniformSpace
open scoped InnerProductSpace
noncomputable section
variable {X : Type} (K : PositiveKernel X)

def kernelPre (_K : PositiveKernel X) := X →₀ ℂ
instance : AddCommGroup (kernelPre K) := inferInstanceAs (AddCommGroup (X →₀ ℂ))
instance : Module ℂ (kernelPre K) := inferInstanceAs (Module ℂ (X →₀ ℂ))

def kernelCoords : kernelPre K ≃ₗ[ℂ] (X →₀ ℂ) := LinearEquiv.refl ℂ _

abbrev kernelCore : PreInnerProductSpace.Core ℂ (kernelPre K) where
  inner a b := (kernelCoords K a).sum fun i z =>
    (kernelCoords K b).sum fun j w => star z * w * K.coeff i j
  conj_inner_symm a b := by
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum,← Complex.star_def,star_mul,star_star,kernel_star]
    simp only [mul_comm,mul_assoc]
  add_left a b c := by
    rw [map_add,Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
  smul_left a b c := by
    rw [map_smul,Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
  re_inner_nonneg a := kernel_nonnegative K _

instance : SeminormedAddCommGroup (kernelPre K) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := kernelCore K)
instance : InnerProductSpace ℂ (kernelPre K) := .ofCore (kernelCore K)

abbrev kernelHilbert := Completion (kernelPre K)
def kernelPoint (x : X) : kernelHilbert K :=
  (kernelCoords K).symm (Finsupp.single x 1)

theorem kernel_inner (x y : X) :
    ⟪kernelPoint K x,kernelPoint K y⟫_ℂ = K.coeff x y := by
  unfold kernelPoint
  rw [Completion.inner_coe]
  change (Finsupp.single x (1 : ℂ)).sum (fun i z =>
    (Finsupp.single y (1 : ℂ)).sum fun j w => star z * w * K.coeff i j) = _
  simp

def kernelBasis (x : X) : kernelPre K := (kernelCoords K).symm (Finsupp.single x 1)

theorem kernel_basis_inner (x y : X) : ⟪kernelBasis K x,kernelBasis K y⟫_ℂ = K.coeff x y := by
  have h := kernel_inner K x y
  unfold kernelPoint at h
  rw [Completion.inner_coe] at h
  exact h

theorem kernel_induction {P : kernelHilbert K → Prop} (hc : IsClosed {x | P x})
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : ℂ) x, P x → P (r • x)) (hp : ∀ i, P (kernelPoint K i))
    (x : kernelHilbert K) : P x := by
  induction x using Completion.induction_on with
  | hp => exact hc
  | ih x =>
    obtain ⟨a,rfl⟩ := (kernelCoords K).symm.surjective x
    induction a using Finsupp.induction with
    | zero => simpa using hz
    | single_add i z a _ _ ih =>
      rw [map_add,Completion.coe_add]
      refine ha _ _ ?_ ih
      have he : Finsupp.single i z = z • Finsupp.single i (1 : ℂ) := by simp
      rw [he,map_smul,Completion.coe_smul]
      exact hs _ _ (hp i)

theorem kernel_dense : Dense (Submodule.span ℂ (Set.range (kernelPoint K)) : Set (kernelHilbert K)) := by
  let W := Submodule.span ℂ (Set.range (kernelPoint K))
  intro x
  change x ∈ W.topologicalClosure
  exact kernel_induction K (P := fun y => y ∈ W.topologicalClosure) W.isClosed_topologicalClosure
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun r _ => Submodule.smul_mem _ r)
    (fun i => W.le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩)) x

end
end Entropy
