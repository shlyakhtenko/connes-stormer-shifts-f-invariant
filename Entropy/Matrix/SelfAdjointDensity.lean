import Entropy.Matrix.FiniteOrbit
import Entropy.Matrix.RealOrbit

namespace Entropy
open WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] {M : AlgebraData} (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))
local notation "K" => PiLp 2 (fun _ : I => H)

def saOrbit (v : K) : selfAdjoint M.carrier →ₗ[ℝ] K where
  toFun a := amplify (π a.val) v
  map_add' a b := by ext i; simp [amplify_apply]
  map_smul' c a := by
    ext i
    change π (c • a.val) (v i) = c • π a.val (v i)
    rw [← Complex.coe_smul,map_smul,ContinuousLinearMap.smul_apply,Complex.coe_smul]

theorem sa_finite_density (v : K) (T : H →L[ℂ] H) (ht : T ∈ normalClosure π)
    (hs : IsSelfAdjoint T) :
    amplify T v ∈ closure (Set.range (saOrbit π v)) := by
  letI := InnerProductSpace.rclikeToReal ℂ K
  change amplify T v ∈ (LinearMap.range (saOrbit π v)).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro z hz
  let q := toLp 2 (Sum.elim (fun i : I => v i) (fun i : I => z i))
  let L := fun p : PiLp 2 (fun _ : I ⊕ I => H) => toLp 2 (fun i : I => p (.inl i))
  let R' := fun p : PiLp 2 (fun _ : I ⊕ I => H) => toLp 2 (fun i : I => p (.inr i))
  have hl : Continuous L := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : I ⊕ I => H) (Sum.inl i))
  have hr : Continuous R' := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : I ⊕ I => H) (Sum.inr i))
  have he : (⟪amplify T v,z⟫_ℂ).re + (⟪v,amplify T z⟫_ℂ).re = 0 := by
    refine finite_vector_transfer π q T ht
      (p := fun p => (⟪L p,z⟫_ℂ).re + (⟪v,R' p⟫_ℂ).re = 0)
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro a
    let b : selfAdjoint M.carrier := ⟨a + star a, by change star (a + star a) = _; rw [star_add,star_star,add_comm]⟩
    have h := (Submodule.mem_orthogonal _ _).mp hz _ (show saOrbit π v b ∈
      LinearMap.range (saOrbit π v) from ⟨b,rfl⟩)
    change (⟪amplify (π (a + star a)) v,z⟫_ℂ).re = 0 at h
    have h' : amplify (π (a + star a)) v = amplify (π a) v + amplify (star (π a)) v := by
      ext i
      simp [amplify_apply,map_star]
    rw [h',inner_add_left,amplify_inner (star (π a)),star_star,Complex.add_re] at h
    exact h
  rw [← hs.star_eq] at he
  rw [amplify_inner (star T),star_star,hs.star_eq] at he
  change (⟪amplify T v,z⟫_ℂ).re = 0
  rw [amplify_inner,hs.star_eq]
  linarith

end
end Entropy
