import Entropy.Matrix.JointExtension
import Entropy.Matrix.MirrorAction

namespace Entropy
open MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  {A : AlgebraData} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

def oppositeChart : (oppositeData A).carrier →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun a := mirror m (star (π (unop a)))
  map_zero' := by change mirror m (star (π 0)) = 0; ext z; simp [mirror_apply]
  map_one' := by change mirror m (star (π 1)) = 1; ext z; simp [mirror_apply,m.invol]
  map_add' := by
    intro a b
    change mirror m (star (π (unop a + unop b))) = _
    ext z
    simp [mirror_apply]
  map_mul' := by
    intro a b
    change mirror m (star (π (unop b * unop a))) = _
    rw [map_mul,star_mul,mirror_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change mirror m (star (π (c • (1 : A)))) = _
    ext z
    simp [mirror_apply,star_smul,m.invol]
  map_star' a := by
    change mirror m (star (π (star (unop a)))) = _
    rw [map_star,mirror_star]

theorem opposite_chart_apply (a : A) : oppositeChart m π (op a) = mirror m (star (π a)) := rfl

theorem opposite_chart_state (a : A) :
    ⟪m.ξ,oppositeChart m π (op a) m.ξ⟫_ℂ = ⟪m.ξ,π a m.ξ⟫_ℂ := by
  rw [opposite_chart_apply,mirror_apply,m.fixed]
  have h := m.anti m.ξ (star (π a) m.ξ)
  rw [m.fixed,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left] at h
  exact h

theorem opposite_chart_cyclic (hd : DenseRange (fun a => π a m.ξ)) :
    DenseRange (fun a => oppositeChart m π a m.ξ) := by
  have he : DenseRange m.J := (show Function.Surjective m.J from
    fun z => ⟨m.J z,m.invol z⟩).denseRange
  intro z
  apply closure_mono _ ((he.comp hd (anti_continuous m.J m.anti)) z)
  rintro _ ⟨a,rfl⟩
  refine ⟨op (star a),?_⟩
  change oppositeChart m π (op (star a)) m.ξ = m.J (π a m.ξ)
  rw [opposite_chart_apply,map_star,star_star,mirror_apply,m.fixed]

theorem opposite_chart_commutant (x : H →L[ℂ] H) :
    x ∈ representationCommutant (oppositeChart m π) ↔ mirror m x ∈ representationCommutant π := by
  rw [commutant_iff,commutant_iff]
  constructor
  · intro h a
    have he := congrArg (mirror m) (h (op (star a)))
    rw [opposite_chart_apply,map_star,star_star,mirror_mul,mirror_mul,mirror_invol] at he
    exact he
  · intro h b
    have he := congrArg (mirror m) (h (star (unop b)))
    rw [map_star,mirror_mul,mirror_mul,mirror_invol] at he
    exact he

theorem opposite_chart_closure (x : H →L[ℂ] H) :
    mirror m x ∈ normalClosure (oppositeChart m π) ↔ x ∈ normalClosure π := by
  unfold normalClosure
  rw [mem_commutant_iff,mem_commutant_iff]
  constructor
  · intro h y hy
    have h' := congrArg (mirror m) (h (mirror m y) ((opposite_chart_commutant m π _).mpr
      (by rw [mirror_invol]; exact hy)))
    rwa [mirror_mul,mirror_mul,mirror_invol,mirror_invol] at h'
  · intro h y hy
    have h' := congrArg (mirror m) (h (mirror m y) ((opposite_chart_commutant m π _).mp hy))
    rwa [mirror_mul,mirror_mul,mirror_invol] at h'

end
end Entropy
