import Entropy.Tree.StrongDecreasing
import Entropy.Tree.SiteField

namespace Entropy
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure LocalProjection (p : Set G → H →L[ℂ] H) : Prop where
  symm : ∀ A u v, ⟪p A u,v⟫_ℂ = ⟪u,p A v⟫_ℂ
  idem : ∀ A v, p A (p A v) = p A v
  local_fixed : ∀ A v, p A v = v ↔ ∀ F : Finset G, ↑F ⊆ A → p ↑F v = v

variable {p : Set G → H →L[ℂ] H}

theorem LocalProjection.restrict_fixed (h : LocalProjection p) {A B : Set G} (hab : A ⊆ B)
    {v : H} (hv : p B v = v) : p A v = v :=
  (h.local_fixed A v).mpr fun F hf => (h.local_fixed B v).mp hv F (hf.trans hab)

theorem LocalProjection.strong [CompleteSpace H] (h : LocalProjection p)
    (f : ℕ → G) (hf : Function.Surjective f) (A : Set G) (v : H) :
    Tendsto (fun n => p (A ∩ initialSites f n) v) atTop (nhds (p A v)) := by
  apply strong_decreasing _ _ (fun n => h.symm _) _ (h.symm _) (h.idem _) _ v
  · intro m n hmn w
    apply h.restrict_fixed _ (h.idem _ w)
    rintro x ⟨hx,j,hj,rfl⟩
    exact ⟨hx,j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hmn),rfl⟩
  intro w
  refine ⟨fun hw n => h.restrict_fixed Set.inter_subset_left hw,?_⟩
  intro hw
  apply (h.local_fixed _ _).mpr
  intro F hF
  have he : ∀ᶠ n in atTop, ∀ x ∈ F, x ∈ initialSites f n := by
    apply F.eventually_all.mpr
    intro x _
    obtain ⟨j,rfl⟩ := hf x
    filter_upwards [eventually_gt_atTop j] with n hn
    exact ⟨j,Finset.mem_range.mpr hn,rfl⟩
  obtain ⟨n,hn⟩ := he.exists
  exact h.restrict_fixed (B := A ∩ initialSites f n) (fun x hx => ⟨hF hx,hn x hx⟩) (hw n)

variable [MeasurableSpace H] [BorelSpace H]

theorem measurable_finite_restriction (F : Finset G) (P : Set G → H →L[ℂ] H) :
    Measurable (fun z : Set G × H => P (z.1 ∩ ↑F) z.2) := by
  classical
  induction F using Finset.induction_on generalizing P with
  | empty => simpa using (P ∅).continuous.measurable.comp (measurable_snd (α := Set G))
  | @insert x F hx ih =>
    have hm : MeasurableSet {z : Set G × H | x ∈ z.1} :=
      measurable_fst (measurableSet_mem x)
    have eq : (fun z : Set G × H => P (z.1 ∩ ↑(insert x F : Finset G)) z.2) =
        fun z => if x ∈ z.1 then P (insert x (z.1 ∩ ↑F)) z.2 else P (z.1 ∩ ↑F) z.2 := by
      funext z
      by_cases h : x ∈ z.1
      · rw [if_pos h,Finset.coe_insert,Set.inter_insert_of_mem h]
      rw [if_neg h,Finset.coe_insert,Set.inter_insert_of_notMem h]
    rw [eq]
    exact Measurable.ite (p := fun z => x ∈ z.1) hm (ih (fun S => P (insert x S))) (ih P)

theorem LocalProjection.measurable [CompleteSpace H] (h : LocalProjection p)
    (f : ℕ → G) (hf : Function.Surjective f) : Measurable (fun z : Set G × H => p z.1 z.2) := by
  classical
  apply measurable_of_tendsto_metrizable
    (f := fun n (z : Set G × H) => p (z.1 ∩ initialSites f n) z.2)
  · intro n
    simpa [initialSites] using measurable_finite_restriction ((Finset.range n).image f) p
  exact tendsto_pi_nhds.mpr fun z => h.strong f hf z.1 z.2

end
end Entropy
