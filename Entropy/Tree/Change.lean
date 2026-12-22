import Entropy.Tree.Basis

namespace Entropy
open Finset FreeGroup
noncomputable section
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {s t : ι → Equiv.Perm α} {o : α}
def turned (s : ι → Equiv.Perm α) (v i : ι) := if i = v then (s v).symm else s i

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
theorem based_of_edges {A : Finset α} (h : Based s o A)
    (he : ∀ i x y, x = s i y ∨ y = s i x → ∃ j, x = t j y ∨ y = t j x) :
    Based t o A := by
  refine ⟨h.1, fun x hx => ?_⟩
  have w := h.2 x hx
  clear hx
  induction w with
  | start h => exact .start h
  | step i _ hx e ih =>
    obtain ⟨j,hj⟩ := he i _ _ e
    exact .step j ih hx hj

omit [Fintype ι] [DecidableEq α] in
theorem turn_based (v : ι) {A : Finset α} :
    Based (turned s v) o A ↔ Based s o A := by
  constructor
  · intro h
    apply based_of_edges h
    intro i x y e
    refine ⟨i, ?_⟩
    by_cases hv : i = v
    · subst i
      simp only [turned, if_true, Equiv.eq_symm_apply] at e
      exact e.elim (fun he => .inr he.symm) (fun he => .inl he.symm)
    · simpa [turned,hv] using e
  · intro h
    apply based_of_edges h
    intro i x y e
    refine ⟨i, ?_⟩
    by_cases hv : i = v
    · subst i
      simp only [turned, if_true, Equiv.eq_symm_apply]
      exact e.elim (fun he => .inr he.symm) (fun he => .inl he.symm)
    · simpa [turned,hv] using e

omit [DecidableEq ι] in
theorem basisInf_congr {a : Finset α → ℝ}
    (hb : ∀ U, Based s o U ↔ Based t o U) (hf : ∀ U, F s a U = F t a U) :
    basisInf s o a = basisInf t o a := by
  unfold basisInf
  apply le_antisymm
  · refine le_iInf fun U => iInf_le_of_le ⟨U.val,(hb _).mpr U.property⟩ ?_
    exact EReal.coe_le_coe_iff.mpr (hf U.val).le
  · refine le_iInf fun U => iInf_le_of_le ⟨U.val,(hb _).mp U.property⟩ ?_
    exact EReal.coe_le_coe_iff.mpr (hf U.val).ge

omit [DecidableEq ι] in
theorem basisInf_permute (σ : Equiv.Perm ι) (a : Finset α → ℝ) :
    basisInf (s ∘ σ) o a = basisInf s o a := by
  refine basisInf_congr (fun U => ?_) (permute_F s σ)
  exact ⟨fun h => based_of_edges h (fun i _ _ e => ⟨σ i,e⟩),
    fun h => based_of_edges h (fun i x y e => ⟨σ.symm i, by simpa using e⟩)⟩

theorem basisInf_turn (v : ι) {a : Finset α → ℝ}
    (hi : ∀ U, a (U.map (s v).toEmbedding) = a U) :
    basisInf (turned s v) o a = basisInf s o a :=
  basisInf_congr (fun _ => turn_based v) (fun A => invert_F s v A hi)

theorem counts_turn (v : ι) (h : CountsTree s o) : CountsTree (turned s v) o := by
  intro A ha
  exact (invert_F s v A (a := size) (by simp [size])).trans (h A ((turn_based v).mp ha))

omit [Fintype ι] [DecidableEq α] in
theorem undo_slide {u v : ι} (hne : u ≠ v) :
    slide (turned (slide s u v) v) u v = turned s v := by
  funext i
  by_cases h : i = u
  · subst i
    ext x
    simp [slide, turned, hne, Ne.symm hne]
  · simp [turned, slide, h, Ne.symm hne]

theorem slide_inf_eq {a : Finset α → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (s i).toEmbedding) = a U) {u v : ι} (hne : u ≠ v)
    (hs : CountsTree s o) (ht : CountsTree (slide s u v) o) :
    basisInf (slide s u v) o a = basisInf s o a := by
  refine le_antisymm (slide_inf_le s o ha hi hne hs ht) ?_
  have hv : slide s u v v = s v := if_neg (Ne.symm hne)
  have hinv (i : ι) (U : Finset α) :
      a (U.map (turned (slide s u v) v i).toEmbedding) = a U := by
    by_cases e : i = v
    · subst i
      rw [turned, if_pos rfl, hv, ← hi v (U.map (s v).symm.toEmbedding)]
      congr 1
      ext x
      simp [mem_map_equiv]
    rw [turned, if_neg e, slide]
    split
    · change a (U.map ((s v).toEmbedding.trans (s u).toEmbedding)) = a U
      rw [← map_map, hi, hi]
    · exact hi i U
  have h := slide_inf_le _ o ha hinv hne (counts_turn v ht)
    (by rw [undo_slide hne]; exact counts_turn v hs)
  rw [undo_slide hne, basisInf_turn v (hi v),
    basisInf_turn v (s := slide s u v) (by rw [hv]; exact hi v)] at h
  exact h

variable {u v : ι}
theorem transvection_eq (b : FreeGroup ι ≃* FreeGroup ι) (hne : u ≠ v)
    {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ g U, a (U.map (Equiv.mulLeft g).toEmbedding) = a U) :
    basisInf (basisShift ((transvection hne).trans b)) 1 a = basisInf (basisShift b) 1 a := by
  rw [← slide_eq_basis]
  apply slide_inf_eq ha (fun i => hi (b (of i))) hne (counts_basis b)
  change CountsTree (slide (basisShift b) u v) 1
  rw [slide_eq_basis b hne]
  exact counts_basis _

/-- A finite sequence of elementary basis changes, read in either direction. -/
inductive BasisPath : (FreeGroup ι ≃* FreeGroup ι) → (FreeGroup ι ≃* FreeGroup ι) → Prop
  | refl (b) : BasisPath b b
  | perm {b c} (σ : Equiv.Perm ι) (h : basisShift c = basisShift b ∘ σ) : BasisPath b c
  | turn {b c} (i : ι) (h : basisShift c = turned (basisShift b) i) : BasisPath b c
  | move (b) {i j : ι} (h : i ≠ j) : BasisPath b ((transvection h).trans b)
  | symm {b c} : BasisPath b c → BasisPath c b
  | trans {b c d} : BasisPath b c → BasisPath c d → BasisPath b d

theorem basisPath_eq {b c : FreeGroup ι ≃* FreeGroup ι} (p : BasisPath b c)
    {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ g U, a (U.map (Equiv.mulLeft g).toEmbedding) = a U) :
    basisInf (basisShift c) 1 a = basisInf (basisShift b) 1 a := by
  induction p with
  | refl => rfl
  | perm σ h => rw [h, basisInf_permute]
  | @turn b c i h => rw [h, basisInf_turn i (hi (b (of i)))]
  | move b h => exact transvection_eq b h ha hi
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ik.trans ih

end
end Entropy
