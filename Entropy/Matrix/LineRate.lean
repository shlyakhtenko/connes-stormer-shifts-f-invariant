import Entropy.Tree.Sublinear
import Entropy.Tree.ConditionalLimit
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
namespace Entropy
open FreeGroup Finset Filter Topology
noncomputable section
local notation "Γ" => FreeGroup Unit

def lineBlock (n : ℕ) : Finset Γ := (range n).image (fun k => of () ^ k)

theorem line_power_injective : Function.Injective (fun k : ℕ => of () ^ k) := by
  intro m n h
  let f := FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ))
  have he := congrArg (fun x => (f x).toAdd) h
  simpa [f] using he

theorem line_power_bound (n : ℕ) : FreeGroup.norm (of () ^ n) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (FreeGroup.norm_mul_le _ _).trans (by rw [FreeGroup.norm_of]; omega)

theorem line_ball (n : ℕ) : leftSet (of () ^ n) (ball Unit n) = lineBlock (2*n+1) := by
  have hcard (k : ℕ) : size (ball Unit k) = 2 * (k : ℝ) + 1 := by
    induction k with
    | zero => simp [size]
    | succ k ih => rw [ball_volume,ih]; simp; ring
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [mem_range] at hk
    rcases le_total n k with h|h
    · refine mem_map.mpr ⟨of () ^ (k-n),mem_ball.mpr ((line_power_bound _).trans (by omega)),?_⟩
      change of () ^ n * of () ^ (k-n) = _
      rw [← pow_add,Nat.add_sub_of_le h]
    refine mem_map.mpr ⟨(of () ^ (n-k))⁻¹,mem_ball.mpr ?_,?_⟩
    · rw [FreeGroup.norm_inv_eq]
      exact (line_power_bound _).trans (by omega)
    change of () ^ n * (of () ^ (n-k))⁻¹ = _
    rw [mul_inv_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le h]
  rw [leftSet,card_map,lineBlock,card_image_of_injective _ line_power_injective,card_range]
  have e := hcard n
  unfold size at e
  exact_mod_cast e.le

theorem line_succ (n : ℕ) :
    lineBlock (n+1) = insert 1 (leftSet (of ()) (lineBlock n)) := by
  ext x
  simp only [lineBlock,leftSet,mem_insert,mem_map_equiv,
    mem_image,mem_range]
  change (∃ k < n+1, of () ^ k = x) ↔ x = 1 ∨ ∃ k < n, of () ^ k = (of ())⁻¹ * x
  constructor
  · rintro ⟨k,hk,rfl⟩
    cases k with
    | zero => exact Or.inl (pow_zero _)
    | succ k => exact Or.inr ⟨k,by omega,by rw [pow_succ',inv_mul_cancel_left]⟩
  rintro (rfl|⟨k,hk,he⟩)
  · exact ⟨0,by omega,pow_zero _⟩
  exact ⟨k+1,by omega,by rw [pow_succ',he,mul_inv_cancel_left]⟩

theorem line_expand (n : ℕ) :
    leftSet (of () ^ n) (expand shift () (ball Unit n)) = lineBlock (2*n+2) := by
  rw [show 2*n+2 = 2*n+1+1 by omega,line_succ,← line_ball]
  have he : leftSet (of () ^ n) (leftSet (of ()) (ball Unit n)) =
      leftSet (of ()) (leftSet (of () ^ n) (ball Unit n)) := by
    unfold leftSet
    rw [Finset.map_map,Finset.map_map]
    congr 1
    ext x
    change of () ^ n * (of () * x) = of () * (of () ^ n * x)
    rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_succ']
  change leftSet _ (ball Unit n ∪ leftSet (of ()) (ball Unit n)) = _
  rw [leftSet,map_union]
  change leftSet _ (ball Unit n) ∪ leftSet (of () ^ n) (leftSet (of ()) (ball Unit n)) = _
  rw [he,line_ball,← line_succ]
  have h : lineBlock (2*n+1) ⊆ lineBlock (2*n+1+1) :=
    image_mono (fun k : ℕ => of () ^ k) (range_mono (Nat.le_succ (2*n+1)))
  apply Subset.antisymm
  · apply union_subset h
    rw [line_succ (2*n+1)]
    exact subset_insert _ _
  rw [line_succ (2*n+1)]
  apply insert_subset
  · exact mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),pow_zero _⟩)
  exact subset_union_right

variable (a : Finset Γ → ℝ) (hs : Submodular a) (hi : ∀ g U, a (leftSet g U) = a U)

include hi in
theorem line_F (n : ℕ) :
    F shift a (ball Unit n) = a (lineBlock (2*n+2)) - a (lineBlock (2*n+1)) := by
  rw [← line_expand,← line_ball,hi,hi]
  simp [F,sub_eq_neg_add]; ring

include hs hi in
theorem line_increments : Antitone (fun n => a (lineBlock (n+1)) - a (lineBlock n)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hm : leftSet (of ()) (lineBlock n) ⊆ leftSet (of ()) (lineBlock (n+1)) :=
    map_subset_map.mpr (image_mono (fun k : ℕ => of () ^ k) (range_mono (Nat.le_succ n)))
  have hn : (1 : Γ) ∉ leftSet (of ()) (lineBlock (n+1)) := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_map.mp h
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    have h' : of () ^ (k+1) = of () ^ 0 := by rw [pow_succ',pow_zero]; exact he
    exact Nat.succ_ne_zero k (line_power_injective h')
  have h := hs.increment hm hn
  rw [← line_succ,← line_succ,hi,hi] at h
  exact h
include hs hi in
theorem line_rate (h₀ : a ∅ = 0)
    (hb : BddBelow (Set.range (fun n => a (lineBlock (n+1)) - a (lineBlock n)))) :
    ∃ r : ℝ, f a = (r : EReal) ∧
      Tendsto (fun n : ℕ => a (lineBlock n) / n) atTop (𝓝 r) := by
  let d := fun n => a (lineBlock (n+1)) - a (lineBlock n)
  have ht : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf (line_increments a hs hi) hb
  refine ⟨⨅ n, d n,?_,?_⟩
  · apply tendsto_nhds_unique (ball_limit hs (fun i => hi (of i)))
    apply EReal.tendsto_coe.mpr
    have he : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
      apply tendsto_atTop_mono (f := id) _ tendsto_id
      intro n
      dsimp
      omega
    exact (ht.comp he).congr (fun n => (line_F a hi n).symm)
  apply ht.cesaro.congr
  intro n
  dsimp [d]
  rw [sum_range_sub (fun i => a (lineBlock i)) n]
  have hz : lineBlock 0 = ∅ := by simp [lineBlock]
  rw [hz,h₀,sub_zero,div_eq_mul_inv,mul_comm]
end
end Entropy
