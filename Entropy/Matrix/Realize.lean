import Entropy.Matrix.PartitionExtension
import Entropy.Matrix.FunctionModel

namespace Entropy
open MeasureTheory MeasurableSpace Filter Finset
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : ModularModel M H} (r : FunctionModel μ s)

structure HasIndicators : Prop where
  one : r.fn 1 =ᵐ[μ] (fun _ => 1)
  add : ∀ x y, r.fn (x + y) =ᵐ[μ] fun ω => r.fn x ω + r.fn y ω
  indicator : ∀ u : Set Ω, MeasurableSet u → ∃ p : M, star p = p ∧
    r.fn p =ᵐ[μ] u.indicator (fun _ => 1)

variable (hr : HasIndicators r)

include hr in
theorem function_sum {I : Type} (A : Finset I) (p : I → M) :
    r.fn (∑ i ∈ A, p i) =ᵐ[μ] fun x => ∑ i ∈ A, r.fn (p i) x := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using r.zero
  | @insert i A hi ih =>
    rw [sum_insert hi]
    filter_upwards [hr.add (p i) (∑ j ∈ A, p j),ih] with x hx he
    rw [hx,he,sum_insert hi]

include hr in
theorem fiber_partition {I : Type} [Fintype I] [DecidableEq I] (q : Ω → I)
    (hq : ∀ i, MeasurableSet {x | q x = i}) :
    ∃ b : LabelPartition I M, ∀ i, r.fn (b.atom i) =ᵐ[μ] {x | q x = i}.indicator (fun _ => 1) := by
  choose p hp he using fun i => hr.indicator _ (hq i)
  refine ⟨⟨p,?_,?_,hp⟩,he⟩
  · apply r.faithful
    filter_upwards [function_sum r hr univ p,ae_all_iff.mpr he,hr.one] with x hx e h1
    rw [hx,h1,sum_eq_single (q x)]
    · simp [e]
    · intro i _ hi
      simp [e,Ne.symm hi]
    · simp
  · intro i j
    apply r.faithful
    filter_upwards [r.mul (p i) (p j),he i,he j,r.zero] with x hx hi hj hz
    rw [hx,hi,hj]
    by_cases h : i = j
    · subst i
      by_cases he' : q x = j <;> simp [hj,he']
    · rw [if_neg h,hz]
      by_cases he' : q x = i
      · simp [he',h]
      · simp [he']

variable {G K : Type} [DecidableEq G] [Fintype K] [DecidableEq K] (Y : G → Ω → K)
  (hm : generateFrom (coordinateEvents Y) ≤ m)

include hr hm in
theorem realize_words (A : Finset G) :
    ∃ b : LabelPartition (Config A K) M, ∀ w,
      r.fn (b.atom w) =ᵐ[μ] (wordEvent Y A w).indicator (fun _ => 1) := by
  let q := fun x (i : A) => Y i x
  have eq (w : Config A K) : wordEvent Y A w = {x | q x = w} := by
    ext x
    exact funext_iff.symm
  simp_rw [eq]
  exact fiber_partition r hr q (fun w => eq w ▸ word_measurable Y hm A w)

omit [DecidableEq G] [Fintype K] in
theorem indicator_action (A : Finset G) (g : G) (hg : g ∈ A) (i : K)
    (w : Config A K) (x y : M)
    (hx : r.fn x =ᵐ[μ] {z | Y g z = i}.indicator (fun _ => 1))
    (hy : r.fn y =ᵐ[μ] (wordEvent Y A w).indicator (fun _ => 1)) :
    x * y = if i = w ⟨g,hg⟩ then y else 0 := by
  apply r.faithful
  filter_upwards [r.mul x y,hx,hy,r.zero] with z hz ex ey h0
  rw [hz,ex,ey]
  by_cases h : z ∈ wordEvent Y A w
  · have e : Y g z = w ⟨g,hg⟩ := h ⟨g,hg⟩
    by_cases hi : i = w ⟨g,hg⟩
    · simp [hi,ey,h,e]
    · simp [hi,h,e,Ne.symm hi,h0]
  · split <;> simp [ey,h,h0]

end
end Entropy
