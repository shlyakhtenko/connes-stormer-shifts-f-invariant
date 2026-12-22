import Entropy.Matrix.LabelTransfer
import Entropy.Matrix.PinchedGenerating
import Entropy.Matrix.ShiftChart
import Entropy.Matrix.ShiftDensity
import Entropy.Matrix.ProductAction

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

  {K : Type} [Fintype K] [DecidableEq K] (l : I → K)


variable {G : Type} [Group G] [DecidableEq G] {T : AlgebraData} [Nontrivial T]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pinched_model_data (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (U : G →* (H ≃ₗᵢ[ℂ] H))
    (hU : ∀ g a, (U g).conjStarAlgEquiv (π a) = π (S.shift g a))
    (ξ : H) (hd : DenseRange (fun x => π x ξ))
    (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (h1 : ω 1 = 1)
    (hw' : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass (fun t => (ν.real {t} : ℂ)) i else 0)
    (m : ModularModel (vnData (normalClosure π)) H)
    (ha : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (hf : ∀ g, U g m.ξ = m.ξ) (hj : ∀ g x, U g (m.J x) = m.J (U g x))
    (u : ChannelFamily (vnData (normalClosure π)) (fun A : Finset G => Config A I))
    (hw'' : ∀ A i k, u.ch A (single i k 1) =
      normalInclusion π (tensorWord (localUnits S.site S.commute (baseHom S b)) i k))
    (hp : ∀ A x y, (jointDensity (modularPair m) (u.ch A) (u.ch A)).matrix x y =
        ∏ g : A, (siteJoint ν).matrix (x.1 g,x.2 g) (y.1 g,y.2 g)) :
    ∃ P : Channel T T,
      (∀ A (i k : Config A I), P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        tensorWord (labelUnits l S b) i k) ∧
      let V := pinchedClosure π P
      ∃ (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
        (m₁ : ModularModel (vnData V) H),
        (∀ x, (φ x : V.toStarSubalgebra).val = π (P x)) ∧
        Generating (concretePredual V) S α φ ∧ m₁.ξ = m.ξ ∧
        DeterminesNormal (concretePredual V) S φ ∧ m₁.J = m.J ∧
        (∀ (a : V.toStarSubalgebra) x, m₁.act a x = a.val x) ∧
        (∀ g a b, (modularPair m₁).form (α g a) (α g b) = (modularPair m₁).form a b) ∧
        ∃ (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
          (v : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
          (∀ A, v.ch A = projectedRestriction S r φ A) ∧
          (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
          (∀ A i k, v.ch A (single i k 1) =
            φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) ∧
          ∀ A x y, (jointDensity (modularPair m₁) (v.ch A) (v.ch A)).matrix x y =
            ∏ g : A, (labelDensity ν l).matrix (x.1 g,x.2 g) (y.1 g,y.2 g) := by
  let N := normalClosure π
  obtain ⟨P,hP,_,ht⟩ := tensor_pinching S b l
  let V := pinchedClosure π P
  let hV := pinched_shift_stable S π P U hU ht
  let β := vnAction V U hV
  obtain ⟨φ,hφ,hg,hdet⟩ := pinched_generating S b l π P hP U hU ht ξ hd
    ω hw h1 (fun t => (ν.real {t} : ℂ))
    hw'
  let f : (vnData V).carrier →⋆ₐ[ℂ] (vnData N).carrier :=
    V.toStarSubalgebra.subtype.codRestrict _ (fun a => pinched_le π P _ a.property)
  let m' := restrictModular (A := vnData V) f m
  have ha' (a : V.toStarSubalgebra) x : m'.act a x = a.val x := ha (f a) x
  have hi := vn_pair_covariance V U hV m' ha' hf hj
  obtain ⟨r,v,hr,hv,ht'⟩ := full_chart_units S b φ β hg.2.1
  refine ⟨P,hP,φ,β,m',hφ,hg,rfl,hdet,rfl,ha',hi,r,v,hr,ht',hv,?_⟩
  intro A
  refine label_density_transfer ν l (modularPair m') (modularPair m) f
    (restrict_modular_form f m) (u.ch A) (v.ch A) ?_ (hp A)
  intro i k
  rw [hv,hw'']
  apply Subtype.ext
  change (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) : V.toStarSubalgebra).val = _
  rw [hφ,hP,label_word_apply]
  split
  · rfl
  · rw [map_zero]; rfl

end
end Entropy
