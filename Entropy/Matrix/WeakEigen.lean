import Entropy.Matrix.WeakCluster

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped ComplexConjugate
variable (N : VonNeumannAlgebra H) (v : H) {t : ℝ} {x : H →L[ℂ] H}

variable {J : Type} {F : Ultrafilter J} {X : J → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem weak_flip (h : weakAlong F X x) (a b : H) :
    Tendsto (fun j => ⟪a,X j b⟫_ℂ) (F : Filter J) (𝓝 ⟪a,x b⟫_ℂ) := by
  simpa only [Function.comp_def,inner_conj_symm] using
    (Complex.continuous_conj.tendsto _).comp (h b a)

theorem weak_commutes (h : weakAlong F X x) (y : H →L[ℂ] H)
    (hy : ∀ᶠ j in (F : Filter J), y * X j = X j * y) : y * x = x * y := by
  ext u
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_right]
  apply tendsto_nhds_unique (h u (y.adjoint w))
  refine (h (y u) w).congr' ?_
  filter_upwards [hy] with j hj
  rw [ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.mul_apply y,hj,
    ContinuousLinearMap.mul_apply]

theorem weak_vn_mem (h : weakAlong F X x) (hn : ∀ j, X j ∈ N) : x ∈ N := by
  rw [← commutant_commutant N,mem_commutant_iff]
  intro y hy
  exact weak_commutes h y (Eventually.of_forall fun j =>
    (mem_commutant_iff.mp hy _ (hn j)).symm)

theorem weak_eigen (h : weakAlong F X x) (hn : ∀ j, stateEigen N v t (X j)) :
    stateEigen N v t x := by
  refine ⟨weak_vn_mem N h (fun j => (hn j).1),fun y hy => ?_⟩
  change ⟪v,x (y v)⟫_ℂ = (t : ℂ) * ⟪v,y (x v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left y]
  apply tendsto_nhds_unique (weak_flip h v (y v))
  refine ((weak_flip h (y.adjoint v) v).const_mul (t : ℂ)).congr (fun j => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact ((hn j).2 _ hy).symm

end
end Entropy
