import Entropy.Matrix.ShiftDensity
import Entropy.Matrix.Power

namespace Entropy
open MeasureTheory Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  [DecidableEq K] (r : I → K) {A : Finset G}
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H)
  (u v : Channel (fullMatrix (Config A I)) M)
  (hv : ∀ X, v X = u (pinch (labels r) X))
  (hp : ∀ x y, (jointDensity p u u).matrix x y =
    ∏ g : A, (siteJoint ν).matrix (x.1 g,x.2 g) (y.1 g,y.2 g))

include hv hp in
theorem pinched_product_entry (i j k l : Config A I) :
    (jointDensity p v v).matrix (i,j) (k,l) =
      if i = j ∧ k = l ∧ labels r i = labels r k then
        (blockWeight (rootMass ν) i : ℂ) * blockWeight (rootMass ν) k else 0 := by
  have he : p.form (u (single k i 1)) (u (single j l 1)) =
      if i = j ∧ k = l then
        (blockWeight (rootMass ν) i : ℂ) * blockWeight (rootMass ν) k else 0 :=
    (hp (i,j) (k,l)).trans (siteJoint_power ν i j k l)
  change p.form (v (single k i 1)) (v (single j l 1)) = _
  rw [hv,hv,pinch_single,pinch_single]
  by_cases h : i = j <;> by_cases e : k = l
  · subst j; subst l
    by_cases a : labels r i = labels r k
    · rw [if_pos a.symm,if_pos a,he]; simp [a]
    · simp [a,Ne.symm a]
  all_goals
    rw [if_neg (show ¬(i = j ∧ k = l ∧ labels r i = labels r k) by tauto)]
    split <;> split <;> simp only [map_zero,LinearMap.zero_apply,he]
    simp [h,e]

variable [Fintype K]
include hv hp in
theorem pinched_product_power
    (w : Channel (fullMatrix I) (fullMatrix I)) (hw : ∀ X, w X = pinch r X)
    (x y : Config A I × Config A I) :
    (jointDensity p v v).matrix x y = ∏ g : A,
      (jointDensity (modularPair (hsModel (diagonal (siteAmplitude ν))
        (amplitude_star ν) (amplitude_trace ν))) w w).matrix (x.1 g,x.2 g) (y.1 g,y.2 g) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  dsimp only
  rw [pinched_product_entry ν r p u v hv hp,hs_density r _ _ _ w hw]
  simp_rw [match_entry]
  by_cases h : i = j ∧ k = l ∧ labels r i = labels r k
  · rw [if_pos h]
    obtain ⟨rfl,rfl,e⟩ := h
    have ht (g : A) : r (i g) = r (k g) := congrFun e g
    simp [siteAmplitude,ht,blockWeight,prod_mul_distrib]
  · rw [if_neg h]
    have he : ∃ g, ¬ (i g = j g ∧ k g = l g ∧ r (i g) = r (k g)) := by
      by_contra! hc
      exact h ⟨funext fun g => (hc g).1,funext fun g => (hc g).2.1,funext fun g => (hc g).2.2⟩
    obtain ⟨g,hg⟩ := he
    exact (prod_eq_zero (mem_univ g) (if_neg hg)).symm

omit [Fintype K] [Nonempty I] [MeasurableSingletonClass I] [IsProbabilityMeasure ν]
  [DecidableEq I] in
theorem amplitude_weights (k : K) :
    blockWeights r (siteAmplitude ν) k = ∑ i, if r i = k then ν.real {i} else 0 := by
  simp [blockWeights,siteAmplitude,rootMass,Complex.normSq_ofReal,← sq,
    Real.sq_sqrt measureReal_nonneg]

include hv hp in
theorem pinched_product_entropies
    (w : Channel (fullMatrix I) (fullMatrix I)) (hw : ∀ X, w X = pinch r X) :
    vonEntropy (jointDensity p v v) =
      size A * spectralSum (fun k => ∑ i, if r i = k then ν.real {i} else 0) ∧
    matrixSiteEntropy p v = size A * spectralSum (fun i => ν.real {i}) := by
  have hd := joint_power_entropies _ _ (pinched_product_power ν r p u v hv hp w hw)
  have hs := hs_entropies r _ (amplitude_star ν) (amplitude_trace ν) w hw
  have he : blockWeights r (siteAmplitude ν) =
      (fun k => ∑ i, if r i = k then ν.real {i} else 0) := funext (amplitude_weights ν r)
  have ha : (fun i => Complex.normSq (siteAmplitude ν i)) = (fun i => ν.real {i}) := by
    funext i
    simp [siteAmplitude,rootMass,Complex.normSq_ofReal,← sq,Real.sq_sqrt measureReal_nonneg]
  exact ⟨hd.1.trans (congrArg (size A * ·) (hs.1.trans (congrArg spectralSum he))),
    hd.2.1.trans (congrArg (size A * ·) (hs.2.trans (congrArg spectralSum ha)))⟩

end
end Entropy
