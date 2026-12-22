import Entropy.Matrix.SampleDensity
import Entropy.Matrix.SampledCenter
import Entropy.Matrix.ShiftChart

namespace Entropy
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
variable {I K ι : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [DecidableEq K] [Fintype K] (l : I → K)
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem (FreeGroup ι) T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : Channel T T)

theorem block_center_value
    (hP : ∀ A (i k : Config A I),
      P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        tensorWord (labelUnits l S b) i k)
    (ξ : H) (hd : DenseRange (fun x => π x ξ))
    (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (h1 : ω 1 = 1)
    (hw' : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass (fun t => (ν.real {t} : ℂ)) i else 0) :
    let V := pinchedClosure π P
    ∀ (φ : Channel T (vnData V)) (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))
      (m : ModularModel (vnData V) H)
      (u : ChannelFamily (vnData V) (fun A : Finset (FreeGroup ι) => Config A I)),
      (∀ x, (φ x : V.toStarSubalgebra).val = π (P x)) →
      Generating (concretePredual V) S α φ →
      (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) →
      (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) →
      (∀ A i k, u.ch A (single i k 1) =
        φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) →
      (∀ A x y, (jointDensity (modularPair m) (u.ch A) (u.ch A)).matrix x y =
        ∏ g : A, (labelDensity ν l).matrix (x.1 g,x.2 g) (y.1 g,y.2 g)) →
      actionValue (modularPair (restrictModular (A := vnData (vnCenter V)) (centerEmbedding V) m))
        (concretePredual (vnCenter V)) (centerAction V α) =
        some ((spectralSum (fun k => ∑ i, if l i = k then ν.real {i} else 0)) : EReal) := by
  intro V φ α m u hφ hg ha hi hu hp
  obtain ⟨s,hs,he,hs'⟩ := label_representatives l
  have hPs (A) (i k : Config A I) :
      P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        tensorWord (labelUnits s S b) i k := by
    have hiff : labels l i = labels l k ↔ labels s i = labels s k :=
      ⟨fun h => funext fun a => (he _ _).mpr (congrFun h a),
       fun h => funext fun a => (he _ _).mp (congrFun h a)⟩
    rw [hP,label_word_apply,label_word_apply]
    simp only [hiff]
  let β := centerAction V α
  let n := restrictModular (A := vnData (vnCenter V)) (centerEmbedding V) m
  obtain ⟨ψ,Q,hQ,hψ,hg'⟩ := sampled_center_generating S b s π P hPs hs' ξ hd ω hw h1
    _ hw' φ α β hφ hg.2.1 (fun _ _ => rfl)
  obtain ⟨r,v,hr,hv,ht⟩ := full_chart_units S b ψ β hg'.2.1
  letI : IsProbabilityMeasure (ν.map s) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite s).aemeasurable
  have hval := vn_label_value (ν.map s) (vnCenter V) n β id S ψ hg'
    (fun a x => ha (centerEmbedding V a) x)
    (fun g a b => hi g (centerEmbedding V a) (centerEmbedding V b)) r v hr ht
    (fun A => sampled_density ν l S b (modularPair m) φ s (modularPair n)
      (centerEmbedding V) (restrict_modular_form _ _) (u.ch A) (v.ch A) (hu A)
      (fun i k => by rw [hv,hψ,hQ]) (hp A))
  have hid : (fun k => ∑ i, if id i = k then (ν.map s).real {i} else 0) =
      (fun k => (ν.map s).real {k}) := by
    funext k
    simp only [id_eq]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; exact if_neg hj
    · simp
  rw [hid,sampled_entropy ν l s hs he] at hval
  ring_nf at hval
  exact hval

end
end Entropy
