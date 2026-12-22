import Entropy.Matrix.MatrixCyclicity
import Entropy.Matrix.ProductMatch
import Entropy.Matrix.ShiftCharts
import Entropy.Matrix.CentralizerValue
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
  {ι : Type} [DecidableEq ι] [Fintype ι]

theorem presented_matching (hrank : 1 < Fintype.card ι)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let A := infiniteMatrixAlgebra (FreeGroup ι) I
    let B := infiniteMatrixAlgebra (FreeGroup ι) J
    let p := matrixProductState ν (FreeGroup ι)
    let q := matrixProductState η (FreeGroup ι)
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η (FreeGroup ι)) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∀ (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : (FreeGroup ι) →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      presentedAction ν (FreeGroup ι) α → presentedAction η (FreeGroup ι) β →
    ∃ (S : TensorSystem (FreeGroup ι) A) (T : TensorSystem (FreeGroup ι) B)
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (c : Matrix J J ℂ ≃⋆ₐ[ℂ] T.base)
      (u : Channel A (vnData V)) (v : Channel B (vnData W)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) ∧
      (∀ g x, (T.site g (c x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → J)) waveSite).val =
        waveSite g x) ∧
      Generating (concretePredual V) S α u ∧ Generating (concretePredual W) T β v ∧
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      ∀ (t : ℝ) (x : p.GNS →L[ℂ] p.GNS), t ≠ 0 →
        stateEigen (shiftClosure ν (FreeGroup ι)) (cyclicVector p) t x → x ≠ 0 →
        matchedCorner (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
          (shiftClosure η (FreeGroup ι)) (cyclicVector q) θ t := by
  intro A B p q V W μ τ α β hα hβ
  obtain ⟨S,T,b,c,u,v,r,m,n,hb,hc,hu,hv,hm,hn,gu,gv,hcouple⟩ :=
    presented_cyclicity ν η hrank hν hη α β hα hβ
  refine ⟨S,T,b,c,u,v,hb,hc,gu,gv,?_⟩
  intro θ hθ heq t x ht hx hne
  obtain ⟨P,Q,hcomm,_,hmir,_,hcyc⟩ := hcouple θ hθ heq
  obtain ⟨hsep,_,_⟩ := shift_charts ν (FreeGroup ι) hν S b hb
  obtain ⟨_,ho,j,hj,he⟩ := shift_charts η (FreeGroup ι) hη T c hc
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  letI : Infinite (FreeGroup ι) := free_rank_infinite ι
  letI : Nontrivial p.GNS := ⟨⟨x (cyclicVector p),0,fun h => hne (hsep x hx.1 h)⟩⟩
  have hd : DenseRange (fun a : (shiftClosure ν (FreeGroup ι)).toStarSubalgebra =>
      a.val (cyclicVector p)) := by
    intro z
    apply closure_mono _ (cyclic_dense p z)
    rintro _ ⟨a,rfl⟩
    exact ⟨normalInclusion (M := A) p.gnsStarAlgHom a,rfl⟩
  refine product_match (U := A) (T := B) T p.gnsStarAlgHom q.gnsStarAlgHom _ _ c
    (cyclicVector p) n hm hn θ hθ _ P Q hcomm hmir hcyc hd hsep ?_ ho j hj
    (fun F i k => ⟨_,he F i k⟩) hx hne ht
  intro a ha ha'
  exact matrix_centralizer_irreducible ν (FreeGroup ι) hν a
    ((stateCentralizer_iff _ _ _).mp ha).1
    (fun d hd' => (VonNeumannAlgebra.mem_commutant_iff.mp ha' d hd').symm)

theorem matrix_shift_matching (hrank : 1 < Fintype.card ι)
    (hν : ∀ i, 0 < ν.real {i}) (hη : ∀ i, 0 < η.real {i}) :
    let A := infiniteMatrixAlgebra (FreeGroup ι) I
    let B := infiniteMatrixAlgebra (FreeGroup ι) J
    let p := matrixProductState ν (FreeGroup ι)
    let q := matrixProductState η (FreeGroup ι)
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
    let W := stateCentralizer (shiftClosure η (FreeGroup ι)) (cyclicVector q)
    let μ := fun a : V.toStarSubalgebra => ⟪cyclicVector p,a.val (cyclicVector p)⟫_ℂ
    let τ := fun a : W.toStarSubalgebra => ⟪cyclicVector q,a.val (cyclicVector q)⟫_ℂ
    ∃ (S : TensorSystem (FreeGroup ι) A) (T : TensorSystem (FreeGroup ι) B)
      (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (c : Matrix J J ℂ ≃⋆ₐ[ℂ] T.base)
      (u : Channel A (vnData V)) (v : Channel B (vnData W))
      (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (β : (FreeGroup ι) →* (vnData W ≃⋆ₐ[ℂ] vnData W)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) ∧
      (∀ g x, (T.site g (c x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → J)) waveSite).val =
        waveSite g x) ∧
      Generating (concretePredual V) S α u ∧ Generating (concretePredual W) T β v ∧
      ∀ θ : vnData V ≃⋆ₐ[ℂ] vnData W, (∀ a, τ (θ a) = μ a) →
      (∀ g a, θ (α g a) = β g (θ a)) →
      ∀ (t : ℝ) (x : p.GNS →L[ℂ] p.GNS), t ≠ 0 →
        stateEigen (shiftClosure ν (FreeGroup ι)) (cyclicVector p) t x → x ≠ 0 →
        matchedCorner (shiftClosure ν (FreeGroup ι)) (cyclicVector p)
          (shiftClosure η (FreeGroup ι)) (cyclicVector q) θ t := by
  intro A B p q V W μ τ
  obtain ⟨α,hα⟩ := exists_presented_action ν (FreeGroup ι) hν
  obtain ⟨β,hβ⟩ := exists_presented_action η (FreeGroup ι) hη
  obtain ⟨S,T,b,c,u,v,h⟩ := presented_matching ν η hrank hν hη α β hα hβ
  exact ⟨S,T,b,c,u,v,α,β,h⟩

end
end Entropy
