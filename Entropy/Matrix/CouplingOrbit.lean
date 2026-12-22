import Entropy.Matrix.CouplingDefect
import Entropy.Matrix.BlockExhaustion

namespace Entropy
open Matrix MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {G I K : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {A B M : AlgebraData} (p : VectorPairing M K) (u : Channel A M) (v : Channel B M)
  (S : TensorSystem G A)
  (j : ∀ U : Finset G, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A)
  (hj : ∀ U, (j U).range = (S.incl U).range)

omit [Nonempty I] in
include S hj in
theorem coupling_orbit_dense (N : VonNeumannAlgebra (couplingSpace p u v))
    (hy : ∀ b : B, couplingRightHom p u v (op b) ∈ N)
    (hx : ∀ U E, couplingLeftHom p u v (j U E) (couplingVector p u v) ∈
      vectorOrbit N (couplingVector p u v)) :
    DenseRange (fun a : N.toStarSubalgebra => a.val (couplingVector p u v)) :=
  let Ω := couplingVector p u v
  let X := couplingLeftHom p u v
  have hc : IsClosed (vectorOrbit N Ω : Set (couplingSpace p u v)) :=
    Submodule.isClosed_topologicalClosure _
  have ha (a : A) : X a Ω ∈ vectorOrbit N Ω :=
    S.dense.denseRange_val.induction_on (p := fun t => X t Ω ∈ vectorOrbit N Ω) a
      (hc.preimage (show Continuous (fun t => X t Ω) from by fun_prop))
      (fun t =>
        let ⟨U,hu⟩ := Set.mem_iUnion.mp t.property
        have h : t.val ∈ (j U).range := (hj U).symm ▸ hu
        Exists.elim h (fun E he => he ▸ hx U E))
  fun z => closure_minimal (Submodule.span_le.mpr
    (show {z | ∃ a : A, ∃ b : B, couplingRightHom p u v (op b) (X a Ω) = z} ⊆
      (vectorOrbit N Ω : Set (couplingSpace p u v)) from
      fun _ ⟨a,b,he⟩ => he ▸ orbit_invariant Ω (hy b) (ha a))) hc (coupling_cyclic p u v z)

include S hj in
theorem coupling_cyclicity [Nontrivial (couplingSpace p u v)]
    (N : VonNeumannAlgebra (couplingSpace p u v))
    (hy : ∀ b : B, couplingRightHom p u v (op b) ∈ N)
    (hn : ‖couplingVector p u v‖ = 1) :
    let Ω := couplingVector p u v
    let f := fun U => (couplingLeftHom p u v).comp (j U)
    (∀ U, representedBlock (f U) ≤ N.commutant) →
    (∀ U i k, i ≠ k → ⟪Ω,siteUnit (f U) i k Ω⟫_ℂ = 0) →
    (∀ U i, ⟪Ω,siteUnit (f U) i i Ω⟫_ℂ ≠ 0) →
    (∀ U, factorEntropy Ω (representedBlock (f U)) N +
      vonEntropy (vectorDensity (f U) Ω hn) = 0) →
    DenseRange (fun a : N.toStarSubalgebra => a.val Ω) :=
  let Ω := couplingVector p u v
  let f := fun U => (couplingLeftHom p u v).comp (j U)
  fun hc hd hp hz =>
    coupling_orbit_dense p u v S j hj N hy (fun U E =>
      defect_orbit Ω hn (f U) (represented_block _) (hc U) (hd U) (hp U) (hz U)
        (f U E) (normalClosure_contains (M := fullMatrix (Config U I)) (f U) E))

end
end Entropy
