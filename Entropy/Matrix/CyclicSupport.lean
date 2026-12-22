import Entropy.Matrix.RelativeJoin
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)
  (v : H)

include hf in
theorem product_annihilator (h : A ≤ N.commutant)
    (hd : ∀ i j, i ≠ j → ⟪v,siteUnit f i j v⟫_ℂ = 0)
    (hp : ∀ i, ⟪v,siteUnit f i i v⟫_ℂ ≠ 0)
    (hind : ∀ x ∈ A, ∀ y ∈ A.commutant, y ∈ N.commutant →
      ⟪v,x (y v)⟫_ℂ = ⟪v,x v⟫_ℂ * ⟪v,y v⟫_ℂ)
    (T : H →L[ℂ] H) (ht : T ∈ N.commutant) (hz : T v = 0) :
    ∀ x ∈ A, T (x v) = 0 := by
  let z := star T * T
  have hm : z ∈ N.commutant := N.commutant.mul_mem (N.commutant.toStarSubalgebra.star_mem' ht) ht
  have he (a b i j : I) :
      ⟪T (siteUnit f i a v),T (siteUnit f j b v)⟫_ℂ =
      ⟪v,siteUnit f a b v⟫_ℂ * ⟪v,siteEntry f i j z v⟫_ℂ := by
    have hm' := entry_inside f (N := N.commutant) (fun r s => h (unit_mem_factor f hf r s)) i j z hm
    rw [← hind _ (unit_mem_factor f hf a b) _ (entry_mem_commutant f hf i j z) hm',
      ← ContinuousLinearMap.mul_apply (siteUnit f a b) (siteEntry f i j z),site_entry_left,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← site_unit_star f i a,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    simp only [z,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hd' (i : I) : ⟪v,siteEntry f i i z v⟫_ℂ = 0 := by
    have hs : ∑ j, T (siteUnit f j j v) = 0 := by
      rw [← map_sum,← ContinuousLinearMap.sum_apply,site_unit_sum,ContinuousLinearMap.one_apply,hz]
    have hk := congrArg (fun w => ⟪T (siteUnit f i i v),w⟫_ℂ) hs
    simp only [inner_sum,inner_zero_right,he] at hk
    rw [sum_eq_single i] at hk
    · exact (mul_eq_zero.mp hk).resolve_left (hp i)
    · intro j _ hj
      rw [hd i j hj.symm,zero_mul]
    · simp
  have hu (i j : I) : T (siteUnit f i j v) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [he,hd',mul_zero]
  intro x hx
  obtain ⟨X,rfl⟩ := (hf x).mp hx
  clear hx
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b ha hb => simp [ha,hb]
  | h_std_basis a b c =>
    have he' : single a b c = c • single a b (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he',map_smul,ContinuousLinearMap.smul_apply,map_smul]
    exact (congrArg (c • ·) (hu a b)).trans (smul_zero _)

def vectorOrbit (N : VonNeumannAlgebra H) (v : H) : Submodule ℂ H :=
  (LinearMap.range (show N.toStarSubalgebra →ₗ[ℂ] H from
    { toFun := fun a => a.val v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })).topologicalClosure

instance (N : VonNeumannAlgebra H) (v : H) : CompleteSpace (vectorOrbit N v) := by
  unfold vectorOrbit
  infer_instance

theorem orbit_self (N : VonNeumannAlgebra H) : v ∈ vectorOrbit N v :=
  Submodule.le_topologicalClosure _ ⟨1,rfl⟩

theorem orbit_invariant {x : H →L[ℂ] H} (hx : x ∈ N) :
    Set.MapsTo x (vectorOrbit N v : Set H) (vectorOrbit N v : Set H) := by
  unfold vectorOrbit
  apply Set.MapsTo.closure _ x.continuous
  rintro _ ⟨y,rfl⟩
  exact ⟨⟨x * y.val,N.mul_mem hx y.property⟩,rfl⟩

theorem orbit_complement_mem (N : VonNeumannAlgebra H) :
    1 - (vectorOrbit N v).starProjection ∈ N.commutant := by
  have h : (vectorOrbit N v).starProjection ∈ N.commutant := by
    apply mem_commutant_iff.mpr
    intro a ha
    ext w
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact orbit_invariant v ha (Submodule.starProjection_apply_mem _ w)
    intro z hz
    change ⟪a w - a ((vectorOrbit N v).starProjection w),z⟫_ℂ = 0
    rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.starProjection_inner_eq_zero _ _ (orbit_invariant v (N.toStarSubalgebra.star_mem' ha) hz)
  exact N.commutant.toStarSubalgebra.sub_mem (N.commutant.one_mem) h

include hf in
theorem product_cyclic_vectors (h : A ≤ N.commutant)
    (hd : ∀ i j, i ≠ j → ⟪v,siteUnit f i j v⟫_ℂ = 0)
    (hp : ∀ i, ⟪v,siteUnit f i i v⟫_ℂ ≠ 0)
    (hind : ∀ x ∈ A, ∀ y ∈ A.commutant, y ∈ N.commutant →
      ⟪v,x (y v)⟫_ℂ = ⟪v,x v⟫_ℂ * ⟪v,y v⟫_ℂ)
    (x : H →L[ℂ] H) (hx : x ∈ A) : x v ∈ vectorOrbit N v := by
  have ht := product_annihilator f hf v h hd hp hind _ (orbit_complement_mem v N)
    (by rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      Submodule.starProjection_eq_self_iff.mpr (orbit_self v N),sub_self]) x hx
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_eq_zero] at ht
  exact Submodule.starProjection_eq_self_iff.mp ht.symm

theorem joint_cyclicity {κ : Type} (X : κ → VonNeumannAlgebra H)
    (Y : VonNeumannAlgebra H) (hy : Y ≤ N)
    (hlocal : ∀ i, ∀ x ∈ X i, x v ∈ vectorOrbit N v)
    (hd : Dense (Submodule.span ℂ {w : H | ∃ i, ∃ x ∈ X i, ∃ y ∈ Y, y (x v) = w} : Set H)) :
    DenseRange (fun a : N.toStarSubalgebra => a.val v) := by
  have hle : Submodule.span ℂ {w : H | ∃ i, ∃ x ∈ X i, ∃ y ∈ Y, y (x v) = w} ≤ vectorOrbit N v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,x,hx,y,hy',rfl⟩
    exact orbit_invariant v (hy hy') (hlocal i x hx)
  intro w
  have he : w ∈ vectorOrbit N v :=
    closure_minimal (show _ ⊆ (vectorOrbit N v : Set H) from hle)
      (by unfold vectorOrbit; exact Submodule.isClosed_topologicalClosure _) (hd w)
  exact he

end
end Entropy
