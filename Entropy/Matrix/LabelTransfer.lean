import Entropy.Matrix.LabelEntropy
import Entropy.Matrix.ProductAction

namespace Entropy
open Matrix MeasureTheory
noncomputable section
variable {I K G : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [Fintype K] [DecidableEq K] (r : I → K)
  {M N : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (q : VectorPairing N H) (f : M →⋆ₐ[ℂ] N)

def labelDensity :=
  jointDensity (modularPair (hsModel (diagonal (siteAmplitude ν))
    (amplitude_star ν) (amplitude_trace ν))) (labelPinching r) (labelPinching r)

theorem label_density_entropy :
    vonEntropy (labelDensity ν r) =
      spectralSum (fun k => ∑ i, if r i = k then ν.real {i} else 0) ∧
    vonEntropy (marginalA (labelDensity ν r)) = spectralSum (fun i => ν.real {i}) := by
  have hs := hs_entropies r _ (amplitude_star ν) (amplitude_trace ν) (labelPinching r)
    (fun _ => rfl)
  have he : blockWeights r (siteAmplitude ν) =
      (fun k => ∑ i, if r i = k then ν.real {i} else 0) := funext (amplitude_weights ν r)
  have ha : (fun i => Complex.normSq (siteAmplitude ν i)) = (fun i => ν.real {i}) := by
    funext i
    simp [siteAmplitude,rootMass,Complex.normSq_ofReal,← sq,Real.sq_sqrt measureReal_nonneg]
  exact ⟨hs.1.trans (congrArg spectralSum he),hs.2.trans (congrArg spectralSum ha)⟩

theorem label_density_transfer (hf : ∀ a b, p.form a b = q.form (f a) (f b))
    {A : Finset G} (u : Channel (fullMatrix (Config A I)) N)
    (v : Channel (fullMatrix (Config A I)) M)
    (hv : ∀ i k, f (v (single i k 1)) =
      if labels r i = labels r k then u (single i k 1) else 0)
    (hp : ∀ x y, (jointDensity q u u).matrix x y =
      ∏ g : A, (siteJoint ν).matrix (x.1 g,x.2 g) (y.1 g,y.2 g))
    (x y : Config A I × Config A I) :
    (jointDensity p v v).matrix x y =
      ∏ g : A, (labelDensity ν r).matrix (x.1 g,x.2 g) (y.1 g,y.2 g) := by
  let w := (homChannel (A := M) (B := N) f).comp v
  have hw (X) : w X = u (pinch (labels r) X) := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add a b ha hb => simp only [map_add,ha,hb]
    | h_std_basis i k z =>
      have hz : single i k z = z • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hz,map_smul,map_smul,map_smul]
      change z • f (v (single i k 1)) = _
      rw [hv,pinch_single]
      split <;> simp
  exact (hf (v (single y.1 x.1 1)) (v (single x.2 y.2 1))).trans
    (pinched_product_power ν r q u w hw hp (labelPinching r) (fun _ => rfl) x y)

attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
section
variable {ι : Type} [DecidableEq ι] [Fintype ι] [CompleteSpace H]
  (V : VonNeumannAlgebra H) (m : ModularModel (vnData V) H)
  (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))

theorem vn_label_value (l : I → K) {T : AlgebraData} (S : TensorSystem (FreeGroup ι) T)
    (φ : Channel T (vnData V))
    (hg : Generating (concretePredual V) S α φ)
    (ha : ∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x)
    (hi : ∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b)
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
    (u : ChannelFamily (vnData V) (fun A : Finset (FreeGroup ι) => Config A I))
    (hr : ∀ A, u.ch A = projectedRestriction S r φ A)
    (ht : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (hp : ∀ A x y, (jointDensity (modularPair m) (u.ch A) (u.ch A)).matrix x y =
      ∏ g : A, (labelDensity ν l).matrix (x.1 g,x.2 g) (y.1 g,y.2 g)) :
    actionValue (modularPair m) (concretePredual V) α =
      some ((2 * spectralSum (fun i => ν.real {i}) -
        spectralSum (fun k => ∑ i, if l i = k then ν.real {i} else 0) : ℝ) : EReal) := by
  have hn := modular_normal m (concretePredual V) (by
    intro x y
    obtain ⟨w,hw⟩ := vn_normal V x y
    refine ⟨w,fun a => ?_⟩
    erw [ha]
    exact hw a)
  have hv := product_action_value (modularPair m) (concretePredual V) α S r φ
    u hr ht hi (modular_symmetry m) hn hg (labelDensity ν l) hp
  rw [(label_density_entropy ν l).1,(label_density_entropy ν l).2] at hv
  exact hv
end
end
end Entropy
