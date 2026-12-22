import Entropy.Matrix.LawCouplingMatch
namespace Entropy
open MeasureTheory Matrix MulOpposite
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] vpGroup vpSpace
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (η : Measure J) [IsProbabilityMeasure η]
  {G : Type} [Group G] [DecidableEq G] [Countable G] [Infinite G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]

theorem law_presented_matching (law : GaboriauLyonsInput G)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let A := infiniteMatrixAlgebra G I
    let B := infiniteMatrixAlgebra G J
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : G →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν G α → presentedAction η G β →
      ∀ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (Z : G →* (q.GNS ≃ₗᵢ[ℂ] q.GNS)),
      implementsProductShift ν G U → implementsProductShift η G Z →
      (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val = (U g).conjStarAlgEquiv a.val) →
      (∀ g (a : W.toStarSubalgebra), (β g a : W.toStarSubalgebra).val = (Z g).conjStarAlgEquiv a.val) →
    ∃ (S : TensorSystem G A) (T : TensorSystem G B)
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (c : Matrix J J ℂ ≃⋆ₐ[ℂ] T.base)
      (u : Channel A (vnData V)) (v : Channel B (vnData W)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ g x, (T.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) ∧
      Generating (concretePredual V) S α u ∧ Generating (concretePredual W) T β v ∧
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      ∀ (t : ℝ) (x : p.GNS →L[ℂ] p.GNS), t ≠ 0 →
        stateEigen (shiftClosure ν G) (cyclicVector p) t x → x ≠ 0 →
        matchedCorner (shiftClosure ν G) (cyclicVector p)
          (shiftClosure η G) (cyclicVector q) θ t := by
  intro A B p q V W μ τ α β hα hβ
  intro U Z hU hZ hU' hZ'
  obtain ⟨S,T,b,c,u,v,r,m,n,hb,hc,hu,hv,hm,hn,gu,gv,hcouple⟩ :=
    enlarged_presented_cyclicity ν η law hν hη α β hα hβ
  refine ⟨S,T,b,c,u,v,hb,hc,gu,gv,?_⟩
  intro θ hθ heq
  obtain ⟨P,Q,hcomm,hcoeff,hmir,hcyc⟩ := hcouple θ hθ heq
  let φ := transportChannel θ u
  let Ω := couplingVector r φ v
  have hΩ : ‖Ω‖ = 1 := by
    have hh : ‖Ω‖^2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re (coupling_unit r φ v)
    nlinarith [norm_nonneg Ω]
  have hform (x : A) (y : B) : r.form (φ x) (v y) = τ (θ (u x) * v y) :=
    (coupling_coefficient r φ v x y).symm.trans (hcoeff x y)
  obtain ⟨_,_,_,_,r',_,_,_,_,_,hr,hi,_⟩ := hβ
  obtain ⟨D,hD,_,hx,hy⟩ := coupling_shift r φ v S.shift T.shift (by
    intro g x y
    rw [hform,hform,gu.2.1,gv.2.1,heq]
    exact (hr _ _).symm.trans ((hi g (θ (u x)) (v y)).trans (hr _ _)))
  refine law_coupling_match ν S b η T c law hη hc hν hb U Z hU hZ
    (couplingLeftHom r φ v) Ω m.ξ hm P D hD hx hΩ n (cyclicVector q) hn rfl θ
    (couplingRightHom r φ v) Q hcomm hmir hθ hcyc α ?_ hU' hy ?_
  · intro g a
    exact (congrArg Subtype.val (heq g a)).trans (hZ' g (θ a))
  apply (coupling_cyclic r φ v).mono
  apply Submodule.span_mono
  rintro _ ⟨a,d,rfl⟩
  exact ⟨a,op d,rfl⟩
end
end Entropy
