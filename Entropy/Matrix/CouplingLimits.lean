import Entropy.Matrix.CentralizerShift
import Entropy.Matrix.Transport
import Entropy.Matrix.Symmetry

namespace Entropy
open Filter Topology MeasureTheory
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {G : Type} [Group G] [DecidableEq G]
  {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
  {M N : AlgebraData}
  {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure LocalEntropyLaw (p : VectorPairing M H) (w : I → ℝ)
    (u : ChannelFamily M (fun A : Finset G => Config A I)) : Prop where
  symm : ∀ a b, p.form a b = p.form b a
  marginal : ∀ A, matrixSiteEntropy p (u.ch A) = size A * spectralSum w
  tests : ∀ A, sInf (matrixTestValues p (u.ch A)) = -size A * spectralSum w + eigenEntropy w A
  exhaust : ∀ {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] (z : Channel (fullMatrix L) M),
    Tendsto (fun B => conditionalEntropy (jointDensity p z (u.ch B)))
      atTop (𝓝 (sInf (matrixTestValues p z)))

variable {p : VectorPairing M H} {q : VectorPairing N K}
  {w : I → ℝ} {t : J → ℝ}
  {u : ChannelFamily M (fun A : Finset G => Config A I)}
  {v : ChannelFamily N (fun A : Finset G => Config A J)}

omit [Group G] in
theorem coupling_limits (a : LocalEntropyLaw p w u) (b : LocalEntropyLaw q t v)
    (θ : M ≃⋆ₐ[ℂ] N) (hp : ∀ x y, q.form (θ x) (θ y) = p.form x y)
    (A : Finset G) :
    let h := fun B C => vonEntropy (jointDensity q (transportChannel θ (u.ch B)) (v.ch C))
    Tendsto (fun B => h A B - size B * spectralSum t) atTop
      (𝓝 (-size A * spectralSum w + eigenEntropy w A)) ∧
    Tendsto (fun B => h B A - size B * spectralSum w) atTop
      (𝓝 (-size A * spectralSum t + eigenEntropy t A)) := by
  intro h
  constructor
  · have hl := b.exhaust (transportChannel θ (u.ch A))
    simp_rw [joint_conditional_difference q b.symm,b.marginal,transport_tests θ p q hp,a.tests] at hl
    exact hl
  · have hi (x y : N) : p.form (θ.symm x) (θ.symm y) = q.form x y := by
      rw [← hp,θ.apply_symm_apply,θ.apply_symm_apply]
    have hl := a.exhaust (transportChannel θ.symm (v.ch A))
    have hk (B : Finset G) :
        vonEntropy (jointDensity p (transportChannel θ.symm (v.ch A)) (u.ch B)) = h B A := by
      have he : transportChannel θ (transportChannel θ.symm (v.ch A)) = v.ch A := by
        apply channel_ext
        exact fun z => θ.apply_symm_apply _
      rw [joint_entropy_exchange p a.symm,← transport_joint θ p q hp,he]
    simp_rw [joint_conditional_difference p a.symm,a.marginal,hk,transport_tests θ.symm q p hi,b.tests] at hl
    exact hl

omit [Group G] in
theorem trace_coupling_limits (a : LocalEntropyLaw p w u) (b : LocalEntropyLaw q t v)
    (τ : M → ℂ) (σ : N → ℂ)
    (hp : ∀ x y, p.form x y = τ (x*y)) (hq : ∀ x y, q.form x y = σ (x*y))
    (θ : M ≃⋆ₐ[ℂ] N) (ht : ∀ x, σ (θ x) = τ x) (A : Finset G) :
    let d := fun B C => jointDensity q (transportChannel θ (u.ch B)) (v.ch C)
    (∀ B C (X : Matrix (Config B I) (Config B I) ℂ) (Y : Matrix (Config C J) (Config C J) ℂ),
      q.form (transportChannel θ (u.ch B) X) (v.ch C Y) = σ (θ (u.ch B X) * v.ch C Y)) ∧
    Tendsto (fun B => vonEntropy (d A B) - size B * spectralSum t) atTop
      (𝓝 (-size A * spectralSum w + eigenEntropy w A)) ∧
    Tendsto (fun B => vonEntropy (d B A) - size B * spectralSum w) atTop
      (𝓝 (-size A * spectralSum t + eigenEntropy t A)) := by
  exact ⟨fun _ _ _ _ => hq _ _,coupling_limits a b θ
    (fun x y => by rw [hq,← map_mul,ht,hp]) A⟩

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance] vpGroup vpSpace

theorem vn_exhaust [CompleteSpace H] (V : VonNeumannAlgebra H)
    (m : ModularModel (vnData V) H)
    (ha : ∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x)
    {T : AlgebraData} (S : TensorSystem G T)
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
    (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (hg : Generating (concretePredual V) S α φ)
    (z : ChannelFamily (vnData V) (fun A : Finset G => Config A I))
    (hr : ∀ A, z.ch A = projectedRestriction S r φ A)
    {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] (y : Channel (fullMatrix L) (vnData V)) :
    Tendsto (fun B => conditionalEntropy (jointDensity (modularPair m) y (z.ch B))) atTop
      (𝓝 (sInf (matrixTestValues (modularPair m) y))) := by
  have hn := modular_normal m (concretePredual V) (by
    intro x y
    obtain ⟨w,hw⟩ := vn_normal V x y
    refine ⟨w,fun a => ?_⟩
    erw [ha]
    exact hw a)
  simp_rw [hr]
  exact generating_projected_limit S r φ (concretePredual V) α hg (modularPair m) y hn

theorem centralizer_entropy_law (G : Type) [Group G] [DecidableEq G]
    [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I)
    [IsProbabilityMeasure ν] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra G I
    let s := matrixProductState ν G
    let ξ := cyclicVector s
    let V := stateCentralizer (shiftClosure ν G) ξ
    let f := fun i => ν.real {i}
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (r : VectorPairing (vnData V) s.GNS)
      (z : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
      (∀ a b : V.toStarSubalgebra, r.form a b = ⟪ξ,a.val (b.val ξ)⟫_ℂ) ∧
      (∀ A i k, (z.ch A (Matrix.single i k 1)).val =
        s.gnsStarAlgHom (if blockWeight f i = blockWeight f k then
          tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0)) ∧
      LocalEntropyLaw r f z := by
  intro T s ξ V f
  obtain ⟨S,b,P,_,hP,φ,α,m,hφ,hg,_,ha,_,htr,r,z,hr,_,hz,hv⟩ := centralizer_shift_data ν G hν
  refine ⟨S,b,modularPair m,z,htr,?_,modular_symmetry m,fun A => (hv A).1,
    fun A => (hv A).2.2,?_⟩
  · intro A i k
    rw [hz]
    exact (hφ _).trans (congrArg s.gnsStarAlgHom (hP A i k))
  · exact fun y => vn_exhaust V m ha S r φ α hg z hr y

end
end Entropy
