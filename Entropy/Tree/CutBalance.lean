import Entropy.Tree.WordCuts
import Entropy.Tree.ConditionalLimit

namespace Entropy
open Topology FreeGroup Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def backExpand (i : ι) (A : (Finset (FreeGroup ι))) := A ∪ A.map (shift i).symm.toEmbedding

omit [Fintype ι] in
theorem translate_back (i : ι) (A : (Finset (FreeGroup ι))) : leftSet (of i) (backExpand i A) = expand shift i A := by
  ext x
  simp only [leftSet,backExpand,expand,shift,mem_map_equiv,mem_union,Equiv.apply_symm_apply,Equiv.symm_symm]
  exact or_comm

variable (m : (Finset (FreeGroup ι)) → (Set (FreeGroup ι)) → ℝ)
  (mono : ∀ A, Monotone (m A))
  (inv : ∀ (i : ι) (A : (Finset (FreeGroup ι))) (U : (Set (FreeGroup ι))), m (leftSet (of i) A) U =
    m A ((fun x => of i * x) ⁻¹' U))
  (dom : ∀ A B : (Finset (FreeGroup ι)), A ⊆ B → ∀ U V : (Set (FreeGroup ι)), U ⊆ V →
    (∀ x ∈ B \ A, x ∉ V \ U) → m A V - m A U ≤ m B V - m B U)

def cutMass (A : (Finset (FreeGroup ι))) (n : ℤ) (k : ℕ) := m A (wordCut n k)

include inv dom in
theorem gap_bound (r : ℕ) (i : ι) (n : ℤ) :
    let A := ball ι r
    let p := letterIndex (i,true)
    let q := letterIndex (i,false)
    (cutMass m A (n+1) p - cutMass m A n (p+1)) +
      (cutMass m A (n+1) q - cutMass m A n (q+1)) ≤
      cutMass m (expand shift i A) (n+1) p - cutMass m (expand shift i A) n p := by
  intro A p q
  let B := expand shift i A
  let C := backExpand i A
  have h₁ := dom A B subset_union_left _ _ (cut_next n (p+1) p) (by
    intro x hx
    apply ray_avoids_gap (r := r) (i := i) (s := true) _ n
    exact mem_sdiff.mpr ⟨(mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2,
      (mem_sdiff.mp hx).2⟩)
  have h₂ := dom A C subset_union_left _ _ (cut_next n (q+1) q) (by
    intro x hx
    apply ray_avoids_gap (r := r) (i := i) (s := false) _ n
    exact mem_sdiff.mpr ⟨(mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2,
      (mem_sdiff.mp hx).2⟩)
  have h₃ : m B (wordCut n p) = m C (wordCut n (q+1)) := by
    rw [show B = leftSet (of i) C from (translate_back i A).symm,inv]
    exact congrArg (m C) (Set.ext fun x => (translate_cuts i n x).1)
  have h₄ : m B (wordCut n (p+1)) = m C (wordCut (n+1) q) := by
    rw [show B = leftSet (of i) C from (translate_back i A).symm,inv]
    exact congrArg (m C) (Set.ext fun x => (translate_cuts i n x).2)
  change _ ≤ cutMass m B (n+1) p - cutMass m B n p
  unfold cutMass
  linarith

include mono in
theorem cut_budget (A : Finset (FreeGroup ι)) (n : ℤ) :
    let d := fun s : ι × Bool => cutMass m A n (letterIndex s + 1) - cutMass m A n (letterIndex s)
    ∑ i : ι, (d (i,true) + d (i,false)) ≤ cutMass m A (n+1) 0 - cutMass m A n 0 := by
  intro d
  let g := fun k => cutMass m A n (k+1) - cutMass m A n k
  let N := Fintype.card (ι × Bool) + 1
  have hs : univ.image (letterIndex (ι := ι)) ⊆ range N := by
    intro k hk
    obtain ⟨s,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.succ_lt_succ (Fintype.equivFin _ s).isLt)
  calc
    _ = ∑ s : ι × Bool, d s := by rw [Fintype.sum_prod_type]; simp
    _ = ∑ k ∈ univ.image (letterIndex (ι := ι)), g k := by
      rw [sum_image letterIndex_injective.injOn]
    _ ≤ ∑ k ∈ range N, g k :=
      sum_le_sum_of_subset_of_nonneg hs (fun k _ _ =>
        sub_nonneg.mpr (mono A (cut_mono n (Nat.le_succ k))))
    _ = cutMass m A n N - cutMass m A n 0 := sum_range_sub (cutMass m A n) N
    _ ≤ _ := sub_le_sub (mono A (cut_next n N 0)) le_rfl

def cutBalance (r : ℕ) (n : ℤ) :=
  let A := ball ι r
  cutMass m A n 0 + ∑ i : ι, (cutMass m (expand shift i A) n (letterIndex (i,true)) -
    (cutMass m A n (letterIndex (i,true)) + cutMass m A n (letterIndex (i,false))))

include mono inv dom in
theorem cut_balance_mono (r : ℕ) : Monotone (cutBalance m r) := by
  apply monotone_int_of_le_succ
  intro n
  let A := ball ι r
  let f := fun (k : ℤ) (i : ι) => cutMass m (expand shift i A) k (letterIndex (i,true)) -
    (cutMass m A k (letterIndex (i,true)) + cutMass m A k (letterIndex (i,false)))
  let d := fun s : ι × Bool => cutMass m A n (letterIndex s + 1) - cutMass m A n (letterIndex s)
  have h : ∑ i, f n i ≤ ∑ i, (f (n+1) i + (d (i,true) + d (i,false))) := by
    apply sum_le_sum
    intro i _
    have he := gap_bound m inv dom r i n
    dsimp only [f,d,A]
    dsimp only at he
    linarith
  rw [sum_add_distrib] at h
  have hb : ∑ i, (d (i,true) + d (i,false)) ≤ cutMass m A (n+1) 0 - cutMass m A n 0 :=
    cut_budget m mono A n
  change cutMass m A n 0 + ∑ i, f n i ≤ cutMass m A (n+1) 0 + ∑ i, f (n+1) i
  linarith

open Filter

theorem cut_balance_limit (r : ℕ) (l : Filter ℤ) (j : Finset (FreeGroup ι) → ℝ)
    (ht : ∀ A k, Tendsto (fun n => cutMass m A n k) l (𝓝 (j A))) :
    Tendsto (cutBalance m r) l (𝓝 (F shift j (ball ι r))) := by
  let A := ball ι r
  have h := (ht A 0).add (tendsto_finsetSum univ (fun i _ =>
    (ht (expand shift i A) (letterIndex (i,true))).sub
      ((ht A (letterIndex (i,true))).add (ht A (letterIndex (i,false))))))
  have he : j A + ∑ i, (j (expand shift i A) - (j A + j A)) = F shift j A := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,F]
    ring
  rw [he] at h
  exact h

include mono inv dom in
theorem cut_cover_nonnegative (r : ℕ) (j : Finset (FreeGroup ι) → ℝ)
    (lo : ∀ A k, Tendsto (fun n => cutMass m A n k) atBot (𝓝 0))
    (hi : ∀ A k, Tendsto (fun n => cutMass m A n k) atTop (𝓝 (j A))) :
    0 ≤ F shift j (ball ι r) := by
  have h := cut_balance_mono m mono inv dom r
  have l := cut_balance_limit m r atBot (fun _ => 0) lo
  simp only [F,mul_zero,sum_const_zero,add_zero] at l
  exact (le_of_tendsto l ((eventually_le_atBot (0 : ℤ)).mono fun _ e => h e)).trans
    (ge_of_tendsto (cut_balance_limit m r atTop j hi)
      ((eventually_ge_atTop (0 : ℤ)).mono fun _ e => h e))

end
end Entropy
