import Entropy.Tree.Sublinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Entropy
open Finset FreeGroup
noncomputable section
variable {ι : Type} [DecidableEq ι] (i : ι)

def domainMap : FreeGroup ι →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))

def domainPath (n : ℕ) : Finset (FreeGroup ι) :=
  (range (n+1)).image (fun k => of i ^ k)

def domainEntropy (A : Finset (FreeGroup ι)) : ℝ :=
  ((A.image (domainMap i)).card : ℝ) * Real.log 2

theorem domain_path_rooted (n : ℕ) : Rooted (domainPath i n) := by
  have hm (k : ℕ) (hk : k ≤ n) : of i ^ k ∈ domainPath i n :=
    mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
  have hz : 1 ∈ domainPath i n := by simpa using hm 0 (Nat.zero_le n)
  refine ⟨hz,?_⟩
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  rw [mem_range] at hk
  induction k with
  | zero => rw [pow_zero]; exact .start hz
  | succ k ih => exact .step i (ih (by omega) (hm k (by omega))) (hm _ (by omega)) (.inl (pow_succ' _ _))

theorem domain_path_image (n : ℕ) :
    (domainPath i n).image (domainMap i) =
      (range (n+1)).image (fun k : ℕ => Multiplicative.ofAdd (k : ℤ)) := by
  rw [domainPath,image_image]
  apply image_congr
  intro k _
  apply Multiplicative.toAdd.injective
  simp [domainMap]

theorem domain_path_card (n : ℕ) :
    ((domainPath i n).image (domainMap i)).card = n+1 := by
  rw [domain_path_image,card_image_of_injective,card_range]
  intro a b h
  exact Int.ofNat_injective (congrArg Multiplicative.toAdd h)

theorem domain_expand_le (j : ι) (n : ℕ) :
    ((expand shift j (domainPath i n)).image (domainMap i)).card ≤ n+2 := by
  rw [← domain_path_card i (n+1)]
  apply card_le_card
  intro x hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
  rcases mem_union.mp hg with h|h
  · exact mem_image_of_mem _ (image_mono _ (range_mono (Nat.le_succ _)) h :
      g ∈ domainPath i (n+1))
  obtain ⟨y,hy,rfl⟩ := mem_map.mp h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hk
  change domainMap i (of j * of i ^ k) ∈ _
  rw [domain_path_image]
  by_cases he : j = i
  · subst j
    refine mem_image.mpr ⟨k+1,mem_range.mpr (by omega),?_⟩
    apply Multiplicative.toAdd.injective
    simp [domainMap,add_comm]
  refine mem_image.mpr ⟨k,mem_range.mpr (by omega),?_⟩
  apply Multiplicative.toAdd.injective
  simp [domainMap,he]

variable [Fintype ι]

theorem domain_entropy_bot (hr : 1 < Fintype.card ι) : f (domainEntropy i) = ⊥ := by
  by_contra h
  obtain ⟨c,_,hc⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 - c / Real.log 2)
  have hw : (1 - (n : ℝ)) * Real.log 2 < c := (lt_div_iff₀ hp).mp (by linarith)
  have hF : c < F shift (domainEntropy i) (domainPath i n) :=
    EReal.coe_lt_coe_iff.mp (hc.trans_le (iInf_le
      (fun A : {A : Finset (FreeGroup ι) // Rooted A} => (F shift (domainEntropy i) A.val : EReal))
      ⟨_,domain_path_rooted i n⟩))
  have he : (∑ j : ι, domainEntropy i (expand shift j (domainPath i n))) ≤
      (Fintype.card ι : ℝ) * (((n : ℝ)+2) * Real.log 2) := by
    refine le_trans (sum_le_sum (g := fun _ : ι => ((n : ℝ)+2) * Real.log 2) ?_) ?_
    · intro j _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast domain_expand_le i j n) hp.le
    simp
  unfold F at hF
  rw [show domainEntropy i (domainPath i n) = ((n : ℝ)+1)*Real.log 2 by
    rw [domainEntropy,domain_path_card,Nat.cast_succ]] at hF
  have hr' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 2 ≤ Fintype.card ι by omega)
  linarith [mul_nonneg (sub_nonneg.mpr hr') (mul_nonneg (Nat.cast_nonneg n) hp.le)]
end
end Entropy
