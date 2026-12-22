import Entropy.Matrix.GraphContraction
import Entropy.Matrix.RelativeTomita

namespace Entropy
open WithLp ClosedSubmodule Complex
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)

theorem relative_graph_rotate {x : H} {y : ψ.GNS}
    (h : toLp 2 (x,y) ∈ relativeTomitaGraph B v ψ) :
    toLp 2 (I • x,(-I) • y) ∈ relativeTomitaGraph B v ψ := by
  let F := fun z : WithLp 2 (H × ψ.GNS) => toLp 2 (I • z.fst,(-I) • z.snd)
  have hc : Continuous F := (WithLp.prod_continuous_toLp ..).comp
    (((WithLp.continuous_fst ..).const_smul I).prodMk
      ((WithLp.continuous_snd ..).const_smul (-I)))
  refine closure_minimal (s := Set.range (relativeTomitaCore B v ψ))
    (t := F ⁻¹' (relativeTomitaGraph B v ψ : Set _)) ?_
    ((relativeTomitaGraph B v ψ).isClosed.preimage hc) h
  rintro _ ⟨a,rfl⟩
  have he : F (relativeTomitaCore B v ψ a) = relativeTomitaCore B v ψ (I • a) := by
    change _ = toLp 2 ((I • a : B.toStarSubalgebra).val v,
      ψ.gnsStarAlgHom (star (I • a)) (cyclicVector (M := vnData B) ψ))
    rw [star_smul,Complex.star_def,conj_I,map_smul,ContinuousLinearMap.smul_apply]
    rfl
  exact Set.mem_preimage.mpr (he.symm ▸ relative_core_mem B v ψ (I • a))

theorem relative_delta_rotate {x z : H} (h : relativeModularRelation B v ψ x z) :
    relativeModularRelation B v ψ (I • x) (I • z) := by
  obtain ⟨y,hy,h⟩ := h
  refine ⟨_,relative_graph_rotate B v ψ hy,?_⟩
  intro a b hb
  have he := h _ _ (relative_graph_rotate B v ψ hb)
  rw [inner_real_eq_re_inner,inner_real_eq_re_inner,inner_smul_right,inner_smul_right] at he
  rw [inner_real_eq_re_inner,inner_real_eq_re_inner,inner_smul_left,inner_smul_left,
    conj_I,map_neg,conj_I]
  simp only [neg_mul,neg_neg,mul_re,neg_re] at he ⊢
  linarith

theorem relative_contraction_I (x : H) :
    graphContraction (relativeTomitaGraph B v ψ) (I • x) =
      I • graphContraction (relativeTomitaGraph B v ψ) x := by
  let G := relativeTomitaGraph B v ψ
  have h : graphDelta G (graphContraction G x) (x - graphContraction G x) := by
    rw [graph_delta_iff,add_sub_cancel]
  have he := (graph_delta_iff G _ _).mp (relative_delta_rotate B v ψ h)
  rwa [← smul_add,add_sub_cancel] at he

end
end Entropy
