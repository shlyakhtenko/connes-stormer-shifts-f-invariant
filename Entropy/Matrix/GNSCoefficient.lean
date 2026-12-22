import Entropy.Matrix.PolarChannels
import Entropy.Matrix.NormalShift

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)
local notation "B" => M.toStarSubalgebra

def preSandwich (a b : B) : StrongDual ℂ B →L[ℂ] StrongDual ℂ B :=
  ContinuousLinearMap.precomp ℂ ((ContinuousLinearMap.mul ℂ B (star a)).comp
    ((ContinuousLinearMap.mul ℂ B).flip b))

theorem preSandwich_mem (a b : B) (w : vectorSpacePredual M) :
    preSandwich M a b w.val ∈ vectorSpacePredual M := by
  refine closure_minimal ?_
    ((Submodule.isClosed_topologicalClosure _).preimage (preSandwich M a b).continuous)
    w.property
  intro x hx
  change preSandwich M a b x ∈ vectorSpacePredual M
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    have he : preSandwich M a b (vectorForm M u v) = vectorForm M (a.val u) (b.val v) := by
      apply ContinuousLinearMap.ext
      intro z
      change ⟪u,(star a.val) (z.val (b.val v))⟫_ℂ = ⟪a.val u,z.val (b.val v)⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    dsimp only
    rw [he]
    exact (preVector M _ _).property

variable (ρ : (vnData M).carrier →ₚ[ℂ] ℂ)
def gnsCoefficient (x y : ρ.GNS) : StrongDual ℂ B :=
  let π : B →L[ℂ] (ρ.GNS →L[ℂ] ρ.GNS) :=
    ρ.gnsStarAlgHom.toLinearMap.mkContinuous 1 (fun a => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le ρ.gnsStarAlgHom a)
  (innerSL ℂ x).comp ((ContinuousLinearMap.apply ℂ ρ.GNS y).comp π)

theorem gns_normal_coeff (w : vectorSpacePredual M) (hw : ∀ z : B, ρ z = w.val z)
    (x y : ρ.GNS) : gnsCoefficient M ρ x y ∈ vectorSpacePredual M := by
  have h : Continuous (fun p : ρ.GNS × ρ.GNS => gnsCoefficient M ρ p.1 p.2) := by
    unfold gnsCoefficient
    fun_prop
  refine (cyclic_dense (M := vnData M) ρ).induction_on
    (p := fun u => gnsCoefficient M ρ u y ∈ vectorSpacePredual M)
    x ((Submodule.isClosed_topologicalClosure _).preimage
      (h.comp (show Continuous (fun u : ρ.GNS => (u,y)) by fun_prop))) ?_
  intro a
  let Ω := cyclicVector (M := vnData M) ρ
  refine (cyclic_dense (M := vnData M) ρ).induction_on
    (p := fun v => gnsCoefficient M ρ (ρ.gnsStarAlgHom a Ω) v ∈ vectorSpacePredual M)
    y ((Submodule.isClosed_topologicalClosure _).preimage
      (h.comp (show Continuous (fun v : ρ.GNS => (ρ.gnsStarAlgHom a Ω,v)) by fun_prop))) ?_
  intro b
  have he : gnsCoefficient M ρ (ρ.gnsStarAlgHom a Ω) (ρ.gnsStarAlgHom b Ω) =
      preSandwich M a b w.val := by
    apply ContinuousLinearMap.ext
    intro z
    change ⟪ρ.gnsStarAlgHom a Ω,ρ.gnsStarAlgHom z (ρ.gnsStarAlgHom b Ω)⟫_ℂ = _
    let z' : (vnData M).carrier := z
    have hm : ρ.gnsStarAlgHom z' (ρ.gnsStarAlgHom b Ω) = ρ.gnsStarAlgHom (z' * b) Ω := by rw [map_mul]; rfl
    erw [hm]
    exact (cyclic_pair (M := vnData M) ρ a (z' * b)).trans (hw _)
  exact he.symm ▸ preSandwich_mem M a b w

end
end Entropy
