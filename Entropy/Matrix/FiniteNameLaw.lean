import Entropy.Matrix.NameLaw

namespace Entropy
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
variable {G I : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I]

def extendName (F : Finset G) (w : Config F I) (x : G) :=
  if h : x ∈ F then w ⟨x,h⟩ else Classical.arbitrary I

omit [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem extend_merge {A B F : Finset G} (hd : Disjoint A B) (he : A ∪ B = F)
    (u : Config A I) (v : Config B I) (w : Config A I) :
    extendName F (mergeConfig hd he (u,v)) ∈ nameEvent A w ↔ u = w := by
  change (∀ i : A, extendName F _ i = w i) ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  have hi : i.val ∈ F := by rw [← he]; exact mem_union_left _ i.property
  simp [extendName,hi,mergeConfig,i.property]

omit [DecidableEq I] in
theorem finite_name_law (p : ∀ A : Finset G, Config A I → ℝ)
    (hp : ∀ A w, 0 ≤ p A w) (ht : ∀ A, ∑ w, p A w = 1)
    (hm : ∀ {A B F : Finset G} (hd : Disjoint A B) (he : A ∪ B = F) (w : Config A I),
      ∑ v : Config B I, p F (mergeConfig hd he (w,v)) = p A w) (F : Finset G) :
    ∃ μ : Measure (G → I), IsProbabilityMeasure μ ∧
      ∀ A : Finset G, A ⊆ F → ∀ w, μ (nameEvent A w) = ENNReal.ofReal (p A w) := by
  let μ : Measure (G → I) := Measure.sum fun i : Config F I =>
    ENNReal.ofReal (p F i) • Measure.dirac (extendName F i)
  refine ⟨μ,⟨?_⟩,?_⟩
  · simp only [μ,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,Measure.smul_apply,
      smul_eq_mul,Measure.dirac_apply' _ MeasurableSet.univ,Set.indicator_of_mem,
      Set.mem_univ,Pi.one_apply,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp F i),ht,ENNReal.ofReal_one]
  intro A ha w
  let B := F \ A
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have he : A ∪ B = F := union_sdiff_of_subset ha
  simp only [μ,Measure.sum_apply _ (name_measurable A w),tsum_fintype,Measure.smul_apply,
    smul_eq_mul,Measure.dirac_apply' _ (name_measurable A w)]
  rw [← Equiv.sum_comp (mergeConfig hd he),Fintype.sum_prod_type,sum_eq_single w]
  · simp only [Set.indicator,extend_merge,if_true,Pi.one_apply,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp _ _),hm hd he]
  · intro u _ hu
    simp [Set.indicator,extend_merge,hu]
  simp

end
end Entropy
