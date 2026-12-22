import Entropy.Matrix.StrongPair

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)

def mirror (x : H →L[ℂ] H) : H →L[ℂ] H where
  toFun u := m.J (x (m.J u))
  map_add' := by intros; simp
  map_smul' := by intros; simp
  cont := by
    have h := anti_continuous m.J m.anti
    fun_prop

theorem mirror_apply (x : H →L[ℂ] H) (u : H) : mirror m x u = m.J (x (m.J u)) := rfl

theorem mirror_invol (x : H →L[ℂ] H) : mirror m (mirror m x) = x := by
  ext u
  simp only [mirror_apply,m.invol]

theorem mirror_mul (x y : H →L[ℂ] H) : mirror m (x*y) = mirror m x * mirror m y := by
  ext u
  simp only [mirror_apply,ContinuousLinearMap.mul_apply,m.invol]

theorem mirror_star (x : H →L[ℂ] H) : mirror m (star x) = star (mirror m x) := by
  ext u
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint (mirror m x),ContinuousLinearMap.adjoint_inner_right,
    mirror_apply,mirror_apply,conjugation_inner,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  have h := m.anti (x (m.J w)) (m.J u)
  rwa [m.invol,eq_comm] at h

include ha in
theorem mirror_commutes (x : H →L[ℂ] H) (hx : x ∈ N) : mirror m x ∈ N.commutant := by
  apply mem_commutant_iff.mpr
  intro y hy
  ext u
  have h := m.commute ⟨y,hy⟩ ⟨x,hx⟩ u
  erw [ha,ha,ha,ha] at h
  exact h

include ha in
theorem opposite_cyclic (hd : DenseRange (fun a : N.toStarSubalgebra => a.val m.ξ)) :
    oppositeCyclic N m.ξ := by
  have hj := anti_continuous m.J m.anti
  have he : DenseRange m.J := (show Function.Surjective m.J from
    fun u => ⟨m.J u,m.invol u⟩).denseRange
  intro u
  apply closure_mono _ ((he.comp hd hj) u)
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨mirror m a.val,mirror_commutes m ha _ a.property⟩,by
    change mirror m a.val m.ξ = m.J (a.val m.ξ)
    rw [mirror_apply,m.fixed]⟩

def oppositeAction : (vnData N).carrier →ₗ[ℂ] (H →L[ℂ] H) where
  toFun a := mirror m (star a.val)
  map_add' := by
    intro a b
    change mirror m (star (a.val+b.val)) = _
    ext u
    simp [mirror_apply]
  map_smul' := by
    intro z a
    change mirror m (star (z • a.val)) = z • mirror m (star a.val)
    ext u
    simp [mirror_apply,star_smul]

theorem opposite_one : oppositeAction m 1 = 1 := by
  change mirror m (star 1) = 1
  ext u
  simp [mirror_apply,m.invol]

theorem opposite_mul (a b : (vnData N).carrier) :
    oppositeAction m (a*b) = oppositeAction m b * oppositeAction m a := by
  change mirror m (star (a.val*b.val)) = _
  rw [star_mul,mirror_mul]; rfl

theorem opposite_star (a : (vnData N).carrier) : oppositeAction m (star a) = star (oppositeAction m a) :=
  mirror_star m (star a.val)

end
end Entropy
