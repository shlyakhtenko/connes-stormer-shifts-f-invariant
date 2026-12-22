import Entropy.Matrix.EigenState
import Entropy.Matrix.ShiftCharts

namespace Entropy
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem shift_eigen_span (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i}) :
    eigenSpanState (shiftClosure ν G) (cyclicVector (matrixProductState ν G)) := by
  let T := infiniteMatrixAlgebra G I
  let p := matrixProductState ν G
  let ξ := cyclicVector p
  let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  obtain ⟨S,⟨b,hb⟩,_⟩ := infinite_matrix_shift G I
  obtain ⟨_,_,j,hr,_,he⟩ := shift_word_charts ν G hν S b hb
  have hd : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  have h1 : p 1 = 1 := productFunctional_one ν G
  have hn : ⟪ξ,ξ⟫_ℂ = 1 := by
    simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul,h1] using cyclic_pair p 1 1
  have hg : DenseRange (fun a => π a ξ) := cyclic_dense p
  refine ⟨hn,Dense.mono ?_ (hg.comp hd.denseRange_val (by fun_prop))⟩
  rintro _ ⟨⟨u,hu⟩,rfl⟩
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hu
  change π (j A X) ξ ∈ Submodule.span ℂ (eigenVectors (shiftClosure ν G) ξ)
  clear hu
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    rw [map_add,map_add,ContinuousLinearMap.add_apply]
    exact Submodule.add_mem _ hX hY
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,ContinuousLinearMap.smul_apply]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    have hpos (l : Config A I) : 0 < blockWeight (rootMass ν) l :=
      Finset.prod_pos fun g _ => Real.sqrt_pos.mpr (hν _)
    exact ⟨_,_,div_pos (hpos i) (hpos k),he A i k,rfl⟩

end
end Entropy
