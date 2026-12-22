import Entropy.Matrix.StateChannels

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
variable {ι : Type} [DecidableEq ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (hp : ∀ g a, s.ρ (α g a) = s.ρ a)
  {T T' : AlgebraData} {S : TensorSystem (FreeGroup ι) T}
  {S' : TensorSystem (FreeGroup ι) T'} {φ : Channel T (vnData M)} {ψ : Channel T' (vnData M)}
  (hg : Generating (concretePredual M) S α φ)
  (hk : Generating (concretePredual M) S' α ψ)

open Filter Topology
local notation "u₁" => stateChart s α hg

/-- A fixed observation has finite matrix coordinates, even for a nonsimple domain. -/
theorem observation_coordinates (B : Block) (w : Channel B.toAlgebraData (vnData M))
    (σ : FaithfulNormalState M) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I),
      Nonempty (MatrixRetract B.toAlgebraData I) := by
  obtain ⟨n,d,hd,⟨j⟩⟩ := finite_block_coordinates B
  have hn : Nonempty (Fin n) := by
    by_contra h
    have hzero : (0 : B) = 1 := by
      apply j.symm.injective
      funext i
      exact (h ⟨i⟩).elim
    have he := congrArg w hzero
    rw [map_zero,w.unital] at he
    have hh := (modularPair σ.model).unit
    rw [← he,map_zero] at hh
    exact zero_ne_one hh
  letI (i : Fin n) : NeZero (d i) := hd i
  let I := Σ i, Fin (d i)
  let r := sumRetract (fun i => Fin (d i))
  let a : Channel (sumAlgebra (fun i => Fin (d i))) B.toAlgebraData := homChannel j
  let b : Channel B.toAlgebraData (sumAlgebra (fun i => Fin (d i))) := homChannel j.symm
  refine ⟨I, inferInstance, inferInstance, ⟨⟨Classical.arbitrary _,0⟩⟩,
    ⟨⟨a.comp r.project, r.embed.comp b, ?_⟩⟩⟩
  intro x
  change j (r.project (r.embed (j.symm x))) = x
  rw [r.retract,j.apply_symm_apply]

/-- Lemma 3.2. Only the conditioning family is generating. The fixed observation
is arbitrary, and the two orders of the pairing have the same limit. -/
theorem state_fixed_observation (B : Block) (w : Channel B.toAlgebraData (vnData M))
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (r : MatrixRetract B.toAlgebraData I) :
    let p := modularPair s.model
    let a := w.comp r.project
    let x := (u₁).family.ch
    let c := sInf (matrixTestValues p a)
    Tendsto (fun U => vonEntropy (jointDensity p a (x U)) - matrixSiteEntropy p (x U))
      atTop (𝓝 c) ∧
    Tendsto (fun U => vonEntropy (jointDensity p (x U) a) - matrixSiteEntropy p (x U))
      atTop (𝓝 c) := by
  intro p a x c
  have h : Tendsto (fun U => vonEntropy (jointDensity p a (x U)) - matrixSiteEntropy p (x U))
      atTop (𝓝 c) :=
    one_sided_limit p (concretePredual M) α S (u₁).retract φ
      (modular_symmetry s.model) (modular_normal s.model _ s.model_normal) hg a _ _
      (fun U => by simp only [x,(u₁).restrict]) (fun U => by simp only [x,(u₁).restrict])
  refine ⟨h,h.congr fun U => ?_⟩
  rw [joint_entropy_exchange p (modular_symmetry s.model) a (x U)]

end
end Entropy
