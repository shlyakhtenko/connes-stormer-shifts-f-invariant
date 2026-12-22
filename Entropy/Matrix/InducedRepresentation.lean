import Entropy.Matrix.InducedOperator

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (N : VonNeumannAlgebra H) (W : I → H →L[ℂ] K)

variable (hc : ∀ i j, (W i).adjoint.comp (W j) ∈ N.commutant)
  (hd : DenseRange (inducedSum N W 1))

include hd in
omit [CompleteSpace K] in
theorem induced_induction {P : K → Prop} (hclosed : IsClosed {x | P x})
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x)) (hw : ∀ i x, P (W i x)) (z : K) : P z := by
  refine hd.induction ?_ hclosed z
  rintro _ ⟨a,rfl⟩
  induction a using Finsupp.induction with
  | zero => rwa [map_zero]
  | single_add i c a _ _ ih =>
    rw [map_add]
    apply ha _ _ _ ih
    rw [inducedSum,Finsupp.linearCombination_single]
    exact hs _ _ (hw _ _)

include hd in
omit [CompleteSpace K] in
theorem induced_ext {S T : K →L[ℂ] K} (h : ∀ i x, S (W i x) = T (W i x)) : S = T := by
  apply ContinuousLinearMap.ext
  exact induced_induction N W hd (P := fun z => S z = T z)
    (isClosed_eq S.continuous T.continuous) (by simp)
    (fun x y hx hy => by simp only [map_add,hx,hy])
    (fun r x hx => by simp only [map_smul,hx]) h

include hc hd in
theorem induced_star (a : N.toStarSubalgebra) :
    inducedOperator N W (star a) = star (inducedOperator N W a) := by
  apply induced_ext N W hd
  intro i x
  apply ext_inner_left ℂ
  let S := inducedOperator N W
  refine induced_induction N W hd
    (P := fun z => ⟪z,S (star a) (W i x)⟫_ℂ = ⟪z,star (S a) (W i x)⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun x y hx hy => by simp only [inner_add_left,hx,hy])
    (fun r x hx => by simp only [inner_smul_left,hx]) ?_
  intro j y
  dsimp only [S]
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      induced_apply N W hc hd,induced_apply N W hc hd]
  exact (induced_pair N W hc a j i y x).symm

def inducedHom (hc : ∀ i j, (W i).adjoint.comp (W j) ∈ N.commutant)
    (hd : DenseRange (inducedSum N W 1)) :
    N.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun := inducedOperator N W
  map_zero' := by
    apply induced_ext N W hd
    intro i x
    rw [induced_apply N W hc hd]
    exact (W i).map_zero
  map_one' := by
    apply induced_ext N W hd
    intro i x
    rw [induced_apply N W hc hd]
    rfl
  map_add' a b := by
    apply induced_ext N W hd
    intro i x
    simp only [ContinuousLinearMap.add_apply,induced_apply N W hc hd]
    exact (W i).map_add (a.val x) (b.val x)
  map_mul' a b := by
    apply induced_ext N W hd
    intro i x
    simp only [ContinuousLinearMap.mul_apply,induced_apply N W hc hd]
    rfl
  commutes' c := by
    apply induced_ext N W hd
    intro i x
    rw [induced_apply N W hc hd,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    exact (W i).map_smul c x
  map_star' := induced_star N W hc hd

end
end Entropy
