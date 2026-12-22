import Entropy.Tree.Moves

namespace Entropy
open Finset FreeGroup
noncomputable section
variable {ι α : Type*} [DecidableEq α] (s : ι → Equiv.Perm α) (o : α)

inductive WalkIn (A : Finset α) : α → Prop where
  | start (h : o ∈ A) : WalkIn A o
  | step {x y} (i : ι) (hy : WalkIn A y) (hx : x ∈ A)
      (edge : x = s i y ∨ y = s i x) : WalkIn A x

def Based (A : Finset α) : Prop := o ∈ A ∧ ∀ x ∈ A, WalkIn s o A x

variable [DecidableEq ι]

omit [DecidableEq ι] [DecidableEq α] in
theorem based_shift {A : Finset (FreeGroup ι)} :
    Based shift 1 A ↔ Rooted A := by
  constructor
  · intro h
    refine ⟨h.1, fun x hx => ?_⟩
    have w := h.2 x hx
    clear hx
    induction w with
    | start h => exact .start h
    | step i _ h e ih => exact .step i ih h e
  · intro h
    refine ⟨h.1, fun x hx => ?_⟩
    have w := h.2 x hx
    clear hx
    induction w with
    | start h => exact .start h
    | step i _ h e ih => exact .step i ih h e

theorem slide_based {u v : ι} (hne : u ≠ v) {A : Finset α} (ha : Based s o A) :
    Based (slide s u v) o (spread (s v).symm A) := by
  let B := spread (s v).symm A
  let t := slide s u v
  have sub : A ⊆ B := subset_union_left
  have hv : t v = s v := if_neg (Ne.symm hne)
  have hu : t u = (s v).trans (s u) := if_pos rfl
  have extra (x : α) (hx : x ∈ A) : (s v).symm x ∈ B :=
    mem_union_right _ (mem_map.mpr ⟨x,hx,rfl⟩)
  have old (x : α) (hx : x ∈ A) : WalkIn t o B x := by
    have w := ha.2 x hx
    clear hx
    induction w with
    | start h => exact .start (sub h)
    | @step x y i hy hx e ih =>
      by_cases h : i = u
      · subst i
        rcases e with e | e
        · have hmem : y ∈ A := by cases hy <;> assumption
          have mid : WalkIn t o B ((s v).symm y) :=
            .step v ih (extra y hmem) (.inr (by simp [hv]))
          exact .step u mid (sub hx) (.inl (by simp [hu, e]))
        · have mid : WalkIn t o B ((s v).symm x) :=
            .step u ih (extra x hx) (.inr (by simp [hu, e]))
          exact .step v mid (sub hx) (.inl (by simp [hv]))
      · exact .step i ih (sub hx) (by simpa [t, slide, h] using e)
  refine ⟨sub ha.1, fun x hx => ?_⟩
  rcases mem_union.mp hx with h | h
  · exact old x h
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact WalkIn.step v (old y hy) (extra y hy) (.inr (by simp [slide,Ne.symm hne]))

variable [Fintype ι]

def basisInf (a : Finset α → ℝ) : EReal :=
  ⨅ A : {A : Finset α // Based s o A}, (F s a A.val : EReal)

omit [DecidableEq α] in
theorem basisInf_shift (a : Finset (FreeGroup ι) → ℝ) : basisInf shift 1 a = f a := by
  unfold basisInf f
  exact le_antisymm
    (le_iInf fun A => iInf_le_of_le ⟨A.val,based_shift.mpr A.property⟩ le_rfl)
    (le_iInf fun A => iInf_le_of_le ⟨A.val,based_shift.mp A.property⟩ le_rfl)

def CountsTree : Prop := ∀ A, Based s o A → F s size A = 1

omit [DecidableEq α] in
theorem counts_shift : CountsTree (shift (ι := ι)) 1 :=
  fun _ h => rooted_size (based_shift.mp h)

theorem slide_inf_le {a : Finset α → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (s i).toEmbedding) = a U) {u v : ι} (hne : u ≠ v)
    (hs : CountsTree s o) (ht : CountsTree (slide s u v) o) :
    basisInf (slide s u v) o a ≤ basisInf s o a := by
  unfold basisInf
  refine le_iInf fun A => ?_
  have hb := slide_based s o hne A.property
  refine iInf_le_of_le ⟨_,hb⟩ (EReal.coe_le_coe_iff.mpr ?_)
  exact slide_F s ha hi hne A.val ((ht _ hb).trans (hs _ A.property).symm)


omit [DecidableEq ι] in
omit [Fintype ι] [DecidableEq α] in
theorem based_map {β : Type*} (t : ι → Equiv.Perm β) (e : α ≃ β)
    (he : ∀ i x, e (s i x) = t i (e x)) {A : Finset α} (h : Based s o A) :
    Based t (e o) (A.map e.toEmbedding) := by
  refine ⟨mem_map.mpr ⟨o,h.1,rfl⟩, fun z hz => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
  change WalkIn t (e o) _ (e x)
  have w := h.2 x hx
  clear hx hz
  induction w with
  | start ho => exact .start (mem_map.mpr ⟨_,ho,rfl⟩)
  | @step x y i _ hx edge ih =>
    refine .step i ih (mem_map.mpr ⟨_,hx,rfl⟩) ?_
    exact edge.imp (fun h => (congrArg e h).trans (he i y))
      (fun h => (congrArg e h).trans (he i x))

omit [DecidableEq ι] in
theorem counts_transport {β : Type*} [DecidableEq β] (t : ι → Equiv.Perm β) (e : α ≃ β)
    (he : ∀ i x, e (s i x) = t i (e x)) (ht : CountsTree t (e o)) : CountsTree s o := by
  intro A ha
  have h := ht _ (based_map s o t e he ha)
  have eq (i : ι) : expand t i (A.map e.toEmbedding) = (expand s i A).map e.toEmbedding := by
    unfold expand
    rw [map_union, map_map, map_map]
    have hmap : e.toEmbedding.trans (t i).toEmbedding = (s i).toEmbedding.trans e.toEmbedding :=
      Function.Embedding.ext fun x => (he i x).symm
    rw [hmap]
  simpa only [F, eq, size, card_map] using h

omit [DecidableEq α] in
theorem counts_basis (b : FreeGroup ι ≃* FreeGroup ι) :
    CountsTree (fun i => Equiv.mulLeft (b (of i))) 1 := by
  apply counts_transport _ _ shift b.symm.toEquiv
  · intro i x
    change b.symm (b (of i) * x) = of i * b.symm x
    simp
  · change CountsTree shift (b.symm 1)
    rw [_root_.map_one]
    exact counts_shift

variable {u v : ι}

def rightMove (u : ι) (z : FreeGroup ι) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift (fun i => if i = u then of u * z else of i)

omit [Fintype ι] [DecidableEq α] in
theorem undo_move (u : ι) {z w : FreeGroup ι}
    (h : rightMove u w z = w⁻¹) (x : FreeGroup ι) :
    rightMove u w (rightMove u z x) = x := by
  have he : ∀ i, ((rightMove u w).comp (rightMove u z)) (of i) = of i := by
    intro i
    by_cases e : i = u
    · subst i
      have hu : rightMove u w (of u) = of u * w := by simp [rightMove]
      have hz : rightMove u z (of u) = of u * z := by simp [rightMove]
      rw [MonoidHom.comp_apply, hz, _root_.map_mul, hu, h, mul_inv_cancel_right]
    · simp [rightMove, e]
  exact (FreeGroup.lift_unique _ he).trans (FreeGroup.lift_of_apply x)

def transvection (hne : u ≠ v) : FreeGroup ι ≃* FreeGroup ι where
  toFun := rightMove u (of v)
  invFun := rightMove u (of v)⁻¹
  left_inv := undo_move u (by simp [rightMove, Ne.symm hne])
  right_inv := undo_move u (by simp [rightMove, Ne.symm hne])
  map_mul' := (rightMove u (of v)).map_mul

def basisShift (b : FreeGroup ι ≃* FreeGroup ι) (i : ι) : Equiv.Perm (FreeGroup ι) :=
  Equiv.mulLeft (b (of i))

omit [Fintype ι] [DecidableEq α] in
theorem slide_eq_basis (b : FreeGroup ι ≃* FreeGroup ι) (hne : u ≠ v) :
    slide (basisShift b) u v = basisShift ((transvection hne).trans b) := by
  funext i
  apply Equiv.ext
  intro x
  by_cases e : i = u
  · subst i
    simp [slide, basisShift, transvection, rightMove]
  · simp [slide, basisShift, transvection, rightMove, e]

omit [DecidableEq α] in
theorem transvection_le (b : FreeGroup ι ≃* FreeGroup ι) (hne : u ≠ v)
    {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ g U, a (U.map (Equiv.mulLeft g).toEmbedding) = a U) :
    basisInf (basisShift ((transvection hne).trans b)) 1 a ≤ basisInf (basisShift b) 1 a := by
  rw [← slide_eq_basis]
  apply slide_inf_le _ _ ha (fun i => hi (b (of i))) hne (counts_basis b)
  change CountsTree (slide (basisShift b) u v) 1
  rw [slide_eq_basis b hne]
  exact counts_basis _

end
end Entropy
