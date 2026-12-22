import Entropy.Matrix.GraphOrthogonal

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open WithLp
local notation "K" => PiLp 2 (fun _ : Option (I × I) => H)
variable (v : H) (a : ℝ)

def jointTrial (x y : H →L[ℂ] H) : K :=
  probeTuple (x v + y v) (fun p : I × I => (a:ℂ) • star x (siteUnit f p.1 p.2 v) -
    siteEntry f p.2 p.1 (star y) v)

def jointSpace (A N : VonNeumannAlgebra H) : Submodule ℝ K where
  carrier := {z | ∃ x ∈ A ⊔ N, ∃ y ∈ N.commutant, jointTrial f v a x y = z}
  zero_mem' := by
    refine ⟨0,(A ⊔ N).zero_mem,0,N.commutant.zero_mem,?_⟩
    ext i
    cases i <;> simp [jointTrial,probeTuple,siteEntry]
  add_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨b,hb,c,hc,rfl⟩
    refine ⟨_,(A ⊔ N).add_mem hx hb,_,N.commutant.add_mem hy hc,?_⟩
    ext i
    cases i <;> simp [jointTrial,probeTuple,siteEntry,mul_add,add_mul,
      Finset.sum_add_distrib,smul_add] <;> abel
  smul_mem' := by
    rintro t _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨_,(A ⊔ N).toStarSubalgebra.smul_mem hx (t:ℂ),_,
      N.commutant.toStarSubalgebra.smul_mem hy (t:ℂ),?_⟩
    change _ = (t:ℂ) • jointTrial f v a x y
    ext i
    cases i <;> simp only [jointTrial,probeTuple,siteEntry,star_smul,
      Complex.star_def,Complex.conj_ofReal,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,
      ContinuousLinearMap.smul_apply,PiLp.smul_apply,smul_add,smul_sub]
    simp [smul_comm t a]

theorem joint_inner (x y : H →L[ℂ] H) (z : K) :
    (⟪jointTrial f v a x y,z⟫_ℂ).re =
      (⟪x v,z none⟫_ℂ).re + (⟪y v,z none⟫_ℂ).re +
      (a * (∑ i, ∑ k, (⟪star x (siteUnit f i k v),z (some (i,k))⟫_ℂ).re) -
        (∑ i, ∑ k, (⟪siteEntry f k i (star y) v,z (some (i,k))⟫_ℂ).re)) := by
  simp only [jointTrial,probeTuple,PiLp.inner_apply,Fintype.sum_option,Fintype.sum_prod_type,
    inner_add_left,inner_sub_left,inner_smul_left,Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp [Complex.re_sum]

include hf in
theorem joint_density (h : A ≤ N.commutant) (ha : 0 < a) :
    oneSlot (I := Option (I × I)) none v ∈ (jointSpace f v a A N).topologicalClosure := by
  letI := InnerProductSpace.rclikeToReal ℂ K
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro z hz
  have he (x : H →L[ℂ] H) (hx : x ∈ A ⊔ N) (y : H →L[ℂ] H) (hy : y ∈ N.commutant) :
      (⟪jointTrial f v a x y,z⟫_ℂ).re = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ ⟨x,hx,y,hy,rfl⟩
  change (⟪oneSlot (I := Option (I × I)) none v,z⟫_ℂ).re = 0
  have hh : ⟪oneSlot (I := Option (I × I)) none v,z⟫_ℂ = ⟪v,z none⟫_ℂ := by
    simp [PiLp.inner_apply,slot_apply,Fintype.sum_option]
  rw [hh]
  refine graph_orthogonal f hf h v (z none) (fun i k => z (some (i,k))) a ?_ ?_ ha
  · intro x hx
    simpa [joint_inner,siteEntry] using he x hx 0 N.commutant.zero_mem
  · intro y hy
    simpa [joint_inner,sub_eq_add_neg] using he 0 (A ⊔ N).zero_mem y hy

end
end Entropy
