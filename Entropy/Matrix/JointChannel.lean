import Entropy.Matrix.JointRecovery
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ
local notation "p" => modularPair s.model

omit [Nonempty I] in
theorem recover_joint_channel (f : I → I → vnData M → ℂ)
    (hg : HasJointGram (A := vnData M) f) (hm : ∀ x, ∑ i, f i i x = s.ρ x) :
    ∃ u : Channel (fullMatrix I) (vnData M), jointEntries s u = f := by
  obtain ⟨K,g,l,c,W,hw⟩ := joint_compression s f hg hm
  let t (i j : I) := (W i).adjoint.comp (W j)
  have ht (i j : I) : t i j ∈ (N).commutant := by
    refine joint_commutant s _ (f j i) ?_
    intro x y
    unfold t
    rw [hw,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  choose d hd using fun i j => joint_reflection s (t i j) (ht i j)
  have hs := reflected_star s W d hd
  have he (i j : I) (x : vnData M) : (p).form x (d i j) = f i j x := by
    have e := hw j i (star x) 1
    rw [star_star,mul_one,map_one,ContinuousLinearMap.one_apply] at e
    rw [modular_formula,hs,s.model_act,s.model_act,s.model_vector,hd,s.model.invol,show s.model.J Ω = Ω by rw [← s.model_vector,s.model.fixed]]
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      ← map_star,e]
    unfold t
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  let A := CStarMatrix.ofMatrix (Matrix.of d)
  have hp : 0 ≤ A := by
    refine faithful_choi (M := vnData M) s.ρ s.faithful A ?_ (reflected_positive s W d hd)
    apply CStarMatrix.ext
    intro i j
    exact hs j i
  obtain ⟨B,hB⟩ := star_factor hp
  have hb (i j : I) : d i j = ∑ k, star (B k i) * B k j := by
    change A i j = _
    rw [hB,CStarMatrix.mul_apply]
    rfl
  have hu : ∑ i, d i i = 1 := by
    apply joint_separates s
    intro x
    rw [map_sum]
    simp only [he,hm]
    rw [modular_formula,star_one,s.model.one,s.model.fixed,s.model_act,s.model_vector]
    have h := s.vector_eq x
    rw [s.equiv_apply] at h
    exact h.symm
  refine ⟨gramChannel d (fun i j => B i j) hb hu,?_⟩
  funext i j x
  change (p).form x (fromUnits d (Matrix.single i j 1)) = _
  rw [fromUnits_single,he]
end
end Entropy
