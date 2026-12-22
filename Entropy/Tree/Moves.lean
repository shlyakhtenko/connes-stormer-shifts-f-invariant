import Entropy.Tree.Translate

/-! Finite entropy comparison under elementary changes of generators. -/
namespace Entropy
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] {a : Finset α → ℝ}

def spread (p : Equiv.Perm α) (U : Finset α) := U ∪ U.map p.toEmbedding

theorem spread_inv (p : Equiv.Perm α) (A : Finset α) :
    (spread p.symm A).map p.toEmbedding = spread p A := by
  ext x
  simp [spread, mem_map_equiv, or_comm]

theorem spread_flip (p : Equiv.Perm α) (A : Finset α)
    (hi : ∀ U, a (U.map p.toEmbedding) = a U) :
    a (spread p.symm A) = a (spread p A) := by
  rw [← spread_inv p, hi]

/-- Compare increments only when the number of new points attains the upper bound. -/
def Charge (a : Finset α → ℝ) (X Y : Finset α) (m d : ℝ) : Prop :=
  size Y - size X ≤ m ∧ (size Y - size X = m → a Y - a X ≤ d)

theorem charge_union (ha : Submodular a) {X U V : Finset α} (hu : U ⊆ X) (hv : U ⊆ V) :
    Charge a X (X ∪ V) (size V - size U) (a V - a U) := by
  have h : U ⊆ X ∩ V := subset_inter hu hv
  have hle : size U ≤ size (X ∩ V) := by unfold size; exact_mod_cast card_le_card h
  have hc : size (X ∪ V) + size (X ∩ V) = size X + size V := by
    unfold size
    exact_mod_cast card_union_add_card_inter X V
  refine ⟨by linarith, fun he => ?_⟩
  have heq : size (X ∩ V) ≤ size U := by linarith
  unfold size at heq
  have hh := ha X V
  rw [← eq_of_subset_of_card_le h (by exact_mod_cast heq)] at hh
  linarith

omit [DecidableEq α] in
theorem charge_twice {X Y Z : Finset α} {m d : ℝ}
    (h : Charge a X Y m d) (k : Charge a Y Z m d) : Charge a X Z (2*m) (2*d) := by
  refine ⟨by linarith [h.1,k.1], fun he => ?_⟩
  linarith [h.2 (by linarith [h.1,k.1]), k.2 (by linarith [h.1,k.1])]

theorem charge_map (ha : Submodular a) (p : Equiv.Perm α)
    (hi : ∀ U, a (U.map p.toEmbedding) = a U)
    {A B X : Finset α} (h : A ⊆ B) (hs : A.map p.toEmbedding ⊆ X) :
    Charge a X (X ∪ B.map p.toEmbedding) (size B - size A) (a B - a A) := by
  have hc := charge_union ha hs (map_subset_map.mpr h)
  simpa only [size, card_map, hi] using hc

variable [Fintype ι] (s : ι → Equiv.Perm α)

theorem permute_F (σ : Equiv.Perm ι) (A : Finset α) :
    F (s ∘ σ) a A = F s a A := by
  unfold F
  rw [← Equiv.sum_comp σ (fun i => a (expand s i A))]
  rfl

variable [DecidableEq ι]

theorem invert_F (v : ι) (A : Finset α) (hi : ∀ U, a (U.map (s v).toEmbedding) = a U) :
    F (fun i => if i = v then (s v).symm else s i) a A = F s a A := by
  unfold F
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : i = v
  · subst i
    simpa [spread, expand] using spread_flip (s v) A hi
  · simp [expand, h]

def slide (u v : ι) (i : ι) : Equiv.Perm α :=
  if i = u then (s v).trans (s u) else s i

omit [Fintype ι] in
theorem slide_charge (ha : Submodular a) (hi : ∀ i U, a (U.map (s i).toEmbedding) = a U)
    {u v : ι} (hne : u ≠ v) (A : Finset α) (i : ι) :
    let B := spread (s v).symm A
    let k : ℝ := 2 - if i = v then 1 else 0
    Charge a (expand s i A) (expand (slide s u v) i B)
      (k * (size B - size A)) (k * (a B - a A)) := by
  intro B k
  let X := expand s i A
  have h : A ⊆ B := subset_union_left
  have h₁ := charge_union ha (show A ⊆ X from subset_union_left) h
  by_cases hiv : i = v
  · have he : expand (slide s u v) i B = X ∪ B := by
      subst i
      ext x
      simp [expand, X, B, slide, spread, mem_map_equiv, Ne.symm hne]
      tauto
    rw [he]
    have hk : k = 1 := by simp [k,hiv]; norm_num
    rw [hk, one_mul, one_mul]
    exact h₁
  have hs : A.map (s i).toEmbedding ⊆ X ∪ B :=
    Subset.trans subset_union_right subset_union_left
  have hk : k = 2 := by simp [k, hiv]
  rw [hk]
  by_cases hiu : i = u
  · have he : expand (slide s u v) i B = (X ∪ B) ∪ (spread (s v) A).map (s i).toEmbedding := by
      subst i
      ext x
      simp only [expand, X, B, slide, spread, mem_union, ite_true, mem_map_equiv,
        Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      tauto
    rw [he]
    have hc := charge_map ha (s i) (hi i) (show A ⊆ spread (s v) A from subset_union_left) hs
    have hsize : size (spread (s v) A) = size B := by
      rw [← spread_inv, size, card_map]
      rfl
    rw [hsize, ← spread_flip (s v) A (hi v)] at hc
    exact charge_twice h₁ hc
  · have he : expand (slide s u v) i B = (X ∪ B) ∪ B.map (s i).toEmbedding := by
      ext x
      simp [expand, X, B, slide, spread, mem_map_equiv, hiu]
      tauto
    rw [he]
    exact charge_twice h₁ (charge_map ha (s i) (hi i) h hs)

/-- The two tree counts force saturation in every summand, independent of signs. -/
theorem slide_F (ha : Submodular a) (hi : ∀ i U, a (U.map (s i).toEmbedding) = a U)
    {u v : ι} (hne : u ≠ v) (A : Finset α)
    (hc : F (slide s u v) size (spread (s v).symm A) = F s size A) :
    F (slide s u v) a (spread (s v).symm A) ≤ F s a A := by
  let B := spread (s v).symm A
  let k (i : ι) : ℝ := 2 - if i = v then 1 else 0
  have hk : ∑ i, k i = 2 * Fintype.card ι - (1 : ℝ) := by
    simp [k, sum_sub_distrib, mul_comm]
  have step (i : ι) : Charge a (expand s i A) (expand (slide s u v) i B)
      (k i * (size B - size A)) (k i * (a B - a A)) := slide_charge s ha hi hne A i
  have total : (∑ i, (size (expand (slide s u v) i B) - size (expand s i A))) =
      ∑ i, k i * (size B - size A) := by
    rw [sum_sub_distrib, ← sum_mul, hk]
    change F (slide s u v) size B = F s size A at hc
    unfold F at hc
    linarith
  have sat := (sum_eq_sum_iff_of_le (fun i _ => (step i).1)).mp total
  have bound := sum_le_sum (s := univ) fun i h => (step i).2 (sat i h)
  rw [sum_sub_distrib, ← sum_mul, hk] at bound
  change F (slide s u v) a B ≤ F s a A
  unfold F
  linarith

end
end Entropy
