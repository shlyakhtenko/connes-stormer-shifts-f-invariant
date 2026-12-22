import Entropy.Matrix.EnlargedCoupling
import Entropy.Matrix.CentralSiteFlip
import Entropy.Matrix.MatrixCyclicity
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
  {G : Type} [Group G] [DecidableEq G] [Countable G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]

/-- Proposition 7.2 for the two matrix product centralizer shifts.
The actions and channels are chosen before the conjugacy. -/
theorem enlarged_presented_cyclicity (law : GaboriauLyonsInput G)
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
    ∃ (S : TensorSystem G A) (T : TensorSystem G B)
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (c : Matrix J J ℂ ≃⋆ₐ[ℂ] T.base)
      (u : Channel A (vnData V)) (v : Channel B (vnData W))
      (r : VectorPairing (vnData W) q.GNS)
      (m : ModularModel (vnData (shiftClosure ν G)) p.GNS)
      (n : ModularModel (vnData (shiftClosure η G)) q.GNS),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ g x, (T.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) ∧
      CentralMarginal (A := A) p.gnsStarAlgHom m u μ V.toStarSubalgebra.subtype ∧
      CentralMarginal (A := B) q.gnsStarAlgHom n v τ W.toStarSubalgebra.subtype ∧
      m.ξ = cyclicVector p ∧ n.ξ = cyclicVector q ∧
      Generating (concretePredual V) S α u ∧ Generating (concretePredual W) T β v ∧
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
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
        ∀ (f : ℕ → G) (k : ℕ), f 0 = 1 → 0 < k →
          ∀ᵐ i ∂law.law, DenseRange (fun a :
            (regionCondition (leftSites S X) (rightSites T Y c) f k i).toStarSubalgebra =>
              a.val Ω) := by
  intro A B p q V W μ τ α β hα hβ
  rcases hα, hβ with
    ⟨⟨S,b,u,m,s,z,hb,gu,hm,hu,hs,_,hz,ez⟩,⟨T,c,v,n,r,t,hc0,gv,hn,hv,hr,hi,ht',et⟩⟩
  refine ⟨S,T,b,c,u,v,r,m,n,hb,hc0,hu,hv,hm,hn,gu,gv,?_⟩
  intro θ ht hθ φ Ω X Y δ
  rcases (letI := product_nontrivial ν G
          Classical.axiomOfChoice (tensor_test_chart S b u z ez)),
    (letI := product_nontrivial η G
     Classical.axiomOfChoice (tensor_test_chart T c v t et)),
    conjugacy_coupling r hu hv hr θ ht with
    ⟨⟨j,hj⟩,⟨k,hk⟩,⟨L,N,hc,_,he⟩⟩
  refine ⟨L,N,hc,fun a b => (coupling_coefficient r φ v a b).trans (hr _ _),he,?_⟩
  have hinv (g : G) (x : A) (y : B) :
      τ (θ (u (S.shift g x)) * v (T.shift g y)) = τ (θ (u x) * v y) := by
    rw [gu.2.1,gv.2.1,hθ]
    exact (hr _ _).symm.trans ((hi g (θ (u x)) (v y)).trans (hr _ _))
  have hw (x : A) : μ (u x) = p x := by
    have hh := hu.coeff x 1
    rw [map_one,ContinuousLinearMap.one_apply,mul_one,hm] at hh
    exact hh.symm.trans (by
      simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair p 1 x)
  have hd (U : Finset G) (i l : Config U I) :
      ⟪Ω,siteUnit (X.comp (j U)) i l Ω⟫_ℂ =
        if i = l then configMass (fun a => (ν.real {a} : ℂ)) i else 0 := by
    have ha := coupling_coefficient r φ v (j U (single i l 1)) 1
    have hY1 : couplingRightHom r φ v (op 1) Ω = Ω :=
      (congrArg (fun f : couplingSpace r φ v →L[ℂ] couplingSpace r φ v => f Ω)
        (map_one (couplingRightHom r φ v))).trans rfl
    change ⟪Ω,X _ (couplingRightHom r φ v (op 1) Ω)⟫_ℂ = _ at ha
    rw [hY1,hr,v.unital,mul_one] at ha
    refine ha.trans ?_
    change τ (θ (u (j U (single i l 1)))) = _
    rw [ht,← (hj U).2,ez,hw]
    exact site_word_state ν S b hb U i l
  have h1 : ∑ i, ν.real {i} = 1 := by rw [sum_measureReal_singleton]; simp
  have h2 : ∑ i, η.real {i} = 1 := by rw [sum_measureReal_singleton]; simp
  have hdiag (U : Finset G) (i : Config U I) :
      ⟪Ω,siteUnit (X.comp (j U)) i i Ω⟫_ℂ ≠ 0 := by
    rw [hd,if_pos rfl]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => Complex.ofReal_ne_zero.mpr (hν (i a)).ne'
  intro f d hf hd'
  refine enlarged_coupling_cyclicity law f d hf hd' hz ht' μ τ hs hr θ ht u v S T j k
    (fun U => (hj U).1) (fun U => (hk U).1) (fun U => (hj U).2) (fun U => (hk U).2)
    hν hη h1 h2 b c hinv (fun U i l hil => (hd U i l).trans (if_neg hil)) hdiag ?_
  intro g _
  let a : vnData V := ⟨_,site_swap_central ν S b hν hb 1 g⟩
  obtain ⟨x,y,hx,_,heq⟩ := he a
  have ex : x = normalInclusion (M := A) p.gnsStarAlgHom (siteSwap S b 1 g) := Subtype.ext hx
  rw [ex,L.local_eq] at heq
  exact ⟨_,N.inside y, (congrArg (fun z : couplingSpace r φ v →L[ℂ] couplingSpace r φ v =>
    z Ω) (site_swap_image S b X 1 g).symm).trans heq⟩

theorem enlarged_matrix_cyclicity (law : GaboriauLyonsInput G)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let A := infiniteMatrixAlgebra G I
    let B := infiniteMatrixAlgebra G J
    let p := matrixProductState ν G
    let q := matrixProductState η G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η G) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∃ (S : TensorSystem G A) (T : TensorSystem G B)
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (c : Matrix J J ℂ ≃⋆ₐ[ℂ] T.base)
      (u : Channel A (vnData V)) (v : Channel B (vnData W))
      (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : G →* (vnData W ≃⋆ₐ[ℂ] vnData W))
      (r : VectorPairing (vnData W) q.GNS)
      (m : ModularModel (vnData (shiftClosure ν G)) p.GNS)
      (n : ModularModel (vnData (shiftClosure η G)) q.GNS),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ g x, (T.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) ∧
      CentralMarginal (A := A) p.gnsStarAlgHom m u μ V.toStarSubalgebra.subtype ∧
      CentralMarginal (A := B) q.gnsStarAlgHom n v τ W.toStarSubalgebra.subtype ∧
      m.ξ = cyclicVector p ∧ n.ξ = cyclicVector q ∧
      Generating (concretePredual V) S α u ∧ Generating (concretePredual W) T β v ∧
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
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
        ∀ (f : ℕ → G) (k : ℕ), f 0 = 1 → 0 < k →
          ∀ᵐ i ∂law.law, DenseRange (fun a :
            (regionCondition (leftSites S X) (rightSites T Y c) f k i).toStarSubalgebra =>
              a.val Ω) := by
  intro A B p q V W μ τ
  obtain ⟨α,hα⟩ := exists_presented_action ν G hν
  obtain ⟨β,hβ⟩ := exists_presented_action η G hη
  obtain ⟨S,T,b,c,u,v,h⟩ := enlarged_presented_cyclicity ν η law hν hη α β hα hβ
  exact ⟨S,T,b,c,u,v,α,β,h⟩

end
end Entropy
