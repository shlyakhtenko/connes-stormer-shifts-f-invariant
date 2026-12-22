import Entropy.Matrix.ComplementaryIntegral

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (v u : H)
local notation "K" => PiLp 2 (fun _ : Bool => H)

def graphRep : vnData N →⋆ₐ[ℂ] (H →L[ℂ] H) := N.toStarSubalgebra.subtype

def graphPair (v u : H) : K := oneSlot false v + oneSlot true u

def graphSpace := closedOrbit (graphRep N) (graphPair v u)

instance graphSpaceComplete : CompleteSpace (graphSpace N v u) := orbitComplete _ _

def graphTest : H →L[ℂ] H := (PiLp.proj 2 _ true).comp
  ((graphSpace N v u).starProjection.comp (oneSlot false))

theorem graph_mem : graphPair v u ∈ graphSpace N v u := by
  apply Submodule.le_topologicalClosure
  refine ⟨1,?_⟩
  change amplify (graphRep N 1) (graphPair v u) = _
  rw [map_one]
  rfl

theorem graph_test_mem : graphTest N v u ∈ N.commutant := by
  apply mem_commutant_iff.mpr
  intro x hx
  exact (commutant_iff (graphRep N) _).mp
    (orbit_entry (graphRep N) (graphPair v u) true false) (⟨x,hx⟩ : N.toStarSubalgebra)

omit [CompleteSpace H] in
theorem slot_pair (y : K) (i : Bool) (w : H) : ⟪y,oneSlot i w⟫_ℂ = ⟪y i,w⟫_ℂ := by
  cases i <;> simp [PiLp.inner_apply,slot_apply]


omit [CompleteSpace H] in
theorem slot_pair_left (y : K) (i : Bool) (w : H) : ⟪oneSlot i w,y⟫_ℂ = ⟪w,y i⟫_ℂ := by
  cases i <;> simp [PiLp.inner_apply,slot_apply]

theorem graph_adjoint (w : H) :
    star (graphTest N v u) w = (graphSpace N v u).starProjection (oneSlot true w) false := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  change ⟪(graphSpace N v u).starProjection (oneSlot false z) true,w⟫_ℂ = _
  rw [← slot_pair,Submodule.inner_starProjection_left_eq_right,slot_pair_left]

theorem graph_test_pos : 0 ≤ (⟪graphTest N v u v,u⟫_ℂ).re := by
  let P := (graphSpace N v u).starProjection
  let b := oneSlot true u
  have he : P (oneSlot false v) + P b = oneSlot false v + b := by
    rw [← map_add]
    exact Submodule.starProjection_eq_self_iff.mpr (graph_mem N v u)
  have hm : P (oneSlot false v) = oneSlot false v + (b-P b) := by
    rw [← add_sub_assoc,← he,add_sub_cancel_right]
  change 0 ≤ (⟪P (oneSlot false v) true,u⟫_ℂ).re
  rw [← slot_pair,hm,inner_add_left,slot_pair_left,slot_apply,if_neg (by decide),inner_zero_right,zero_add]
  have hz : ⟪b-P b,P b⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ b)
  change 0 ≤ (⟪b-P b,b⟫_ℂ).re
  rw [show ⟪b-P b,b⟫_ℂ = ⟪b-P b,b-P b⟫_ℂ by rw [inner_sub_right,hz,sub_zero]]
  exact (sq_nonneg _).trans_eq (norm_sq_eq_re_inner (𝕜 := ℂ) (b-P b))

theorem graph_second (w : H) :
    (⟪(graphSpace N v u).starProjection (oneSlot true w) true,w⟫_ℂ).re =
      ‖(graphSpace N v u).starProjection (oneSlot true w)‖ ^ 2 := by
  let b := oneSlot true w
  let P := (graphSpace N v u).starProjection
  have hz : ⟪b-P b,P b⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ b)
  rw [← slot_pair,Submodule.inner_starProjection_left_eq_right]
  rw [inner_sub_left,sub_eq_zero] at hz
  change (⟪b,P b⟫_ℂ).re = _
  rw [hz]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (P b)).symm

theorem graph_transfer (p : H → H → Prop) (hp : IsClosed {y : K | p (y false) (y true)})
    (h : ∀ n ∈ N, p (n v) (n u)) (y : K) (hy : y ∈ graphSpace N v u) : p (y false) (y true) := by
  refine closure_minimal (s := (LinearMap.range (orbitMap (graphRep N)
    (graphPair v u)) : Set K)) ?_ hp hy
  rintro _ ⟨n,rfl⟩
  change p (n.val (graphPair v u false)) (n.val (graphPair v u true))
  simpa [graphPair,slot_apply] using h n.val n.property

end
end Entropy
