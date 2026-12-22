import Entropy.Matrix.EigenCommutant
import Entropy.Matrix.ModuleVariationalDilation
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H) (h : eigenSpanState M ξ)

include h in
theorem module_eigen_test (a : H →L[ℂ] H) (ha : a ∈ M)
    (ht : ∀ t : ℝ, t ≠ 0 → ∀ x, stateEigen M ξ t x →
      vecForm ξ (a*x) = vecForm ξ (x*a)) : a ∈ stateCentralizer M ξ := by
  obtain ⟨J,_,hi,hj,he⟩ := eigen_conjugation M ξ h.2
  have hJ := anti_continuous J hj
  refine (stateCentralizer_iff M ξ _).mpr ⟨ha,?_⟩
  intro b hb
  let P := fun z : PiLp 2 (fun _ : Bool => H) =>
    ⟪ξ,a (z false)⟫_ℂ = ⟪J (z true),a ξ⟫_ℂ
  have hs : (Submodule.span ℂ (eigenPairs M ξ) : Set _) ⊆ {z | P z} := by
    intro z hz
    change ⟪ξ,a (z false)⟫_ℂ = ⟪J (z true),a ξ⟫_ℂ
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hu hv =>
      simp only [PiLp.add_apply,map_add,inner_add_right,inner_add_left,hu,hv]
    | smul _ _ _ hu =>
      simp only [PiLp.smul_apply,map_smulₛₗ,RingHom.id_apply,inner_smul_right,
        inner_smul_left,starRingEnd_self_apply,hu]
    | mem _ hz =>
      obtain ⟨x,c,hc,hx,rfl⟩ := hz
      have hk : J ((c : ℂ) • x ξ) = star x ξ := by
        rw [map_smulₛₗ,Complex.conj_ofReal,he x c hc hx,smul_inv_smul₀ (by exact_mod_cast hc.ne')]
      simp only [graphPair,PiLp.add_apply,slot_apply,if_true,if_false,Bool.false_eq_true,
        Bool.true_eq_false,zero_add,add_zero,hk,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
      exact ht _ (pow_ne_zero _ hc.ne') x hx
  have hh : P (graphPair (b ξ) (J (star b ξ))) :=
    closure_minimal hs (isClosed_eq (by fun_prop) (by fun_prop))
      (eigen_pair_mem M ξ J hi hj he h.2 hb)
  simpa [P,graphPair,slot_apply,hi,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left] using hh

include h in
theorem module_eigen_dual : eigenSpanState M.commutant ξ ∧
    vectorOrbit (stateCentralizer M ξ) ξ ≤ vectorOrbit (stateCentralizer M.commutant ξ) ξ := by
  obtain ⟨m,rfl,ha,hd⟩ := (eigen_state_model_iff M ξ).mp h
  refine ⟨commutant_eigen_state m ha hd,?_⟩
  intro v hv
  refine closure_minimal (s := Set.range (fun a : (stateCentralizer M m.ξ).toStarSubalgebra =>
    a.val m.ξ)) ?_ (Submodule.isClosed_topologicalClosure _) hv
  rintro _ ⟨a,rfl⟩
  have hx : stateEigen M m.ξ ((1:ℝ)^2) a.val := by
    obtain ⟨hm,he⟩ := (stateCentralizer_iff M m.ξ _).mp a.property
    refine ⟨hm,fun y hy => ?_⟩
    simpa only [one_pow,Complex.ofReal_one,one_mul] using
      (show vecForm m.ξ (a.val*y) = vecForm m.ξ (y*a.val) from he y hy)
  have hm := mirror_state_eigen m ha hd (inv_pos.mpr zero_lt_one)
    (reciprocal_eigen M m.ξ zero_lt_one hx)
  have hc : mirror m (star a.val) ∈ stateCentralizer M.commutant m.ξ := by
    refine (stateCentralizer_iff _ _ _).mpr ⟨hm.1,fun y hy => ?_⟩
    have he := hm.2 y hy
    rw [inv_one,one_pow,Complex.ofReal_one,one_mul] at he
    exact he
  have he : mirror m (star a.val) m.ξ = a.val m.ξ := by
    rw [mirror_apply,m.fixed,spectral_conjugation m ha hd zero_lt_one hx,Complex.ofReal_one,one_smul]
  change a.val m.ξ ∈ vectorOrbit (stateCentralizer M.commutant m.ξ) m.ξ
  rw [← he]
  exact orbit_invariant _ hc (orbit_self _ _)

include h in
theorem module_eigen_orbit :
    vectorOrbit (stateCentralizer M ξ) ξ = vectorOrbit (stateCentralizer M.commutant ξ) ξ := by
  obtain ⟨hd,hle⟩ := module_eigen_dual M ξ h
  exact le_antisymm hle (by simpa using (module_eigen_dual M.commutant ξ hd).2)
end
end Entropy
