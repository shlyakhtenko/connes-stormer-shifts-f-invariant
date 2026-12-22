import Entropy.Tree.Strip
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Entropy
open Finset
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] (f : ℕ → G) (n : ℕ) (i : RankTwo → G)

def imageBlock (s : RankTwo) : Finset G := by
  classical
  exact ((range n).filter fun j => i s * f j ∉ enlargement f i j).image (fun j => i s * f j)

theorem image_block_mem (s : RankTwo) (x : G) :
    x ∈ imageBlock f n i s ↔ ∃ j < n, i s * f j = x ∧ x ∉ enlargement f i j := by
  classical
  simp only [imageBlock,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨j,⟨hj,he⟩,rfl⟩
    exact ⟨j,hj,rfl,he⟩
  rintro ⟨j,hj,rfl,he⟩
  exact ⟨j,⟨hj,he⟩,rfl⟩

theorem image_block_size (s : RankTwo) (hn : 0 < n) (hf : f 0 = 1) :
    i s ∈ imageBlock f n i s ∧ (imageBlock f n i s).card ≤ n := by
  classical
  constructor
  · refine (image_block_mem f n i s _).mpr ⟨0,hn,by simp [hf],?_⟩
    rintro ⟨j,hj,_⟩
    omega
  exact card_image_le.trans ((card_filter_le _ _).trans (card_range n).le)

theorem image_blocks_disjoint (hi : Function.Injective i) {s t : RankTwo} (hst : s ≠ t) :
    Disjoint (imageBlock f n i s) (imageBlock f n i t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha,ha'⟩ := (image_block_mem f n i s x).mp hx
  obtain ⟨b,_,hb,hb'⟩ := (image_block_mem f n i t x).mp hy
  rcases lt_trichotomy a b with h|rfl|h
  · exact hb' ⟨a,h,s,ha⟩
  · exact hst (hi (mul_right_cancel (ha.trans hb.symm)))
  exact ha' ⟨b,h,t,hb⟩

theorem image_blocks_cover :
    (⋃ s, (imageBlock f n i s : Set G)) = enlargement f i n := by
  classical
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨j,hj,e,_⟩ := (image_block_mem f n i s x).mp h
    exact ⟨j,hj,s,e⟩
  intro h
  have he : ∃ j, j < n ∧ ∃ s, i s * f j = x := h
  obtain ⟨hj,s,e⟩ := Nat.find_spec he
  refine ⟨s,(image_block_mem f n i s x).mpr ⟨Nat.find he,hj,e,?_⟩⟩
  rintro ⟨k,hk,t,ht⟩
  exact Nat.find_min he hk ⟨hk.trans hj,t,ht⟩

theorem image_block_reroot (s t : RankTwo) :
    imageBlock f n (rerootMap s i) t =
      (imageBlock f n i (s*t)).image (fun x => (i s)⁻¹ * x) := by
  ext x
  rw [image_block_mem,mem_image]
  constructor
  · rintro ⟨j,hj,rfl,he⟩
    refine ⟨i (s*t) * f j,(image_block_mem f n i _ _).mpr ⟨j,hj,rfl,?_⟩,by simp [rerootMap,mul_assoc]⟩
    exact fun h => he (by simpa [rerootMap,mul_assoc] using
      (reroot_enlargement f i s j _).mpr h)
  rintro ⟨y,hy,rfl⟩
  obtain ⟨j,hj,rfl,he⟩ := (image_block_mem f n i _ _).mp hy
  exact ⟨j,hj,by simp [rerootMap,mul_assoc],fun h => he ((reroot_enlargement f i s j _).mp h)⟩
end
end Entropy
