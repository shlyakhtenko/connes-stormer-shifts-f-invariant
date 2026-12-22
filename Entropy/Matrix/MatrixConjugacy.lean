import Entropy.Matrix.ConjugacyLocal
import Entropy.Matrix.MatrixMarginal
import Entropy.Matrix.TransportMarginal

namespace Entropy
open MeasureTheory Matrix MulOpposite
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (η : Measure J) [IsProbabilityMeasure η]
  (G : Type) [Group G] [DecidableEq G]

theorem product_nontrivial (ν : Measure I) [IsProbabilityMeasure ν] (G : Type) [DecidableEq G] :
    Nontrivial (infiniteMatrixAlgebra G I).carrier :=
  ⟨⟨1,0,fun h => by
    have e := congrArg (matrixProductState ν G) h
    have h1 : matrixProductState ν G 1 = 1 := productFunctional_one ν G
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩

/-- Both equations of Lemma 6.1 on the same representation as the mirror identity. -/
theorem matrix_conjugacy_entropy (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let A := infiniteMatrixAlgebra G I
    let B := infiniteMatrixAlgebra G J
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
    ∃ (S : TensorSystem G A) (T : TensorSystem G B)
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (c : Matrix J J ℂ ≃⋆ₐ[ℂ] T.base)
      (u : Channel A (vnData V)) (v : Channel B (vnData W))
      (r : VectorPairing (vnData W) q.GNS)
      (m : ModularModel (vnData (shiftClosure ν G)) p.GNS)
      (n : ModularModel (vnData (shiftClosure η G)) q.GNS)
      (j : ∀ U : Finset G, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A)
      (k : ∀ U : Finset G, Matrix (Config U J) (Config U J) ℂ →⋆ₐ[ℂ] B),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ g x, (T.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) ∧
      CentralMarginal (A := A) p.gnsStarAlgHom m u μ V.toStarSubalgebra.subtype ∧
      CentralMarginal (A := B) q.gnsStarAlgHom n v τ W.toStarSubalgebra.subtype ∧
      m.ξ = cyclicVector p ∧ n.ξ = cyclicVector q ∧
      (∀ U, (j U).range = (S.incl U).range) ∧ (∀ U, (k U).range = (T.incl U).range) ∧
      let φ := transportChannel θ u
      let Ω := couplingVector r φ v
      let X := couplingLeftHom r φ v
      let Y : (oppositeData B).carrier →⋆ₐ[ℂ] (couplingSpace r φ v →L[ℂ] couplingSpace r φ v) := couplingRightHom r φ v
      let δ := oppositeChart n q.gnsStarAlgHom
      ∃ (L : NormalRealization (A := A) p.gnsStarAlgHom X m.ξ Ω)
        (N : NormalRealization δ Y n.ξ Ω),
        (∀ x y, Commute (L.act x) (N.act y)) ∧
        (∀ a b, ⟪Ω,X a (Y (op b) Ω)⟫_ℂ = τ (θ (u a) * v b)) ∧
        (∀ a : vnData V, ∃ (x : (shiftClosure ν G).toStarSubalgebra)
          (y : (normalClosure δ).toStarSubalgebra),
          x.val = a.val ∧ y.val = mirror n (star (θ a).val) ∧ L.act x Ω = N.act y Ω) ∧
        ∀ U : Finset G,
          size U * spectralSum (fun i => ν.real {i}) +
            factorEntropy Ω (representedBlock (X.comp (j U))) (normalClosure Y) =
              eigenEntropy (fun i => ν.real {i}) U ∧
          size U * spectralSum (fun i => η.real {i}) +
            factorEntropy Ω (representedBlock (transposedBlock Y (k U))) (normalClosure X) =
              eigenEntropy (fun i => η.real {i}) U := by
  intro A B p q V W μ τ θ ht
  rcases matrix_marginal ν G hν, matrix_marginal η G hη with
    ⟨⟨S,b,u,_,m,s,z,hb,_,hm,hu,hs,_,hz,ez⟩,⟨T,c,v,_,n,r,t,hc0,_,hn,hv,hr,_,ht',et⟩⟩
  rcases (letI := product_nontrivial ν G
          Classical.axiomOfChoice (tensor_test_chart S b u z ez)),
    (letI := product_nontrivial η G
     Classical.axiomOfChoice (tensor_test_chart T c v t et)),
    conjugacy_coupling r hu hv hr θ ht with
    ⟨⟨j,hj⟩,⟨k,hk⟩,⟨L,N,hc,_,he⟩⟩
  exact ⟨S,T,b,c,u,v,r,m,n,j,k,hb,hc0,hu,hv,hm,hn,fun U => (hj U).1,fun U => (hk U).1,L,N,hc,
    fun a b => coupling_coefficient r (transportChannel θ u) v a b |>.trans (hr _ _), he,
    conjugacy_local_entropy hz ht' μ τ hs hr θ ht u v S T j k
      (fun U => (hj U).1) (fun U => (hk U).1) (fun U => (hj U).2) (fun U => (hk U).2)⟩

end
end Entropy
