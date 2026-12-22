import Entropy.Tree.CutBalance

namespace Entropy
open Finset
noncomputable section
variable {G : Type} [DecidableEq G] (h : Finset G → ℝ)

def siteInfo (A U : Finset G) := h A + h U - h (A ∪ U)

def infoSet (A : Finset G) (U : Set G) : Set ℝ :=
  {z | ∃ F : Finset G, Disjoint A F ∧ (↑F : Set G) ⊆ U ∧ siteInfo h A F = z}

def infoCut (A : Finset G) (U : Set G) := sSup (infoSet h A U)

theorem info_nonempty (A : Finset G) (U : Set G) :
    (infoSet h A U).Nonempty := ⟨_,∅,by simp,by simp,rfl⟩

theorem info_lub {j : Finset G → ℝ} (ht : ∀ A, IsLUB (infoSet h A Set.univ) (j A))
    (A : Finset G) (U : Set G) : IsLUB (infoSet h A U) (infoCut h A U) := by
  refine isLUB_csSup (info_nonempty h A U) ?_
  refine ⟨j A,?_⟩
  rintro _ ⟨F,hF,_,rfl⟩
  exact (ht A).1 ⟨F,hF,Set.subset_univ _,rfl⟩

theorem info_cut_mono {j : Finset G → ℝ} (ht : ∀ A, IsLUB (infoSet h A Set.univ) (j A))
    (A : Finset G) : Monotone (infoCut h A) := by
  intro U V huv
  apply (info_lub h ht A U).2
  rintro _ ⟨F,hF,hU,rfl⟩
  exact (info_lub h ht A V).1 ⟨F,hF,hU.trans huv,rfl⟩

theorem info_monotone (hs : Submodular h) (A : Finset G) {F K : Finset G}
    (hf : F ⊆ K) (hd : Disjoint A K) : siteInfo h A F ≤ siteInfo h A K := by
  have he := hs.block hf hd
  rw [union_comm K,union_comm F] at he
  unfold siteInfo
  linarith

theorem info_increment (hs : Submodular h) {A B X Y W : Finset G}
    (hab : A ⊆ B) (hy : Y ⊆ X) (hx : X ⊆ B ∪ Y) (hd : Disjoint W (B ∪ Y)) :
    siteInfo h A (X ∪ W) - siteInfo h A X ≤ siteInfo h B (Y ∪ W) - siteInfo h B Y := by
  have h₁ := hs.block hy (hd.mono_right hx)
  have h₂ := hs.block (show A ∪ X ⊆ B ∪ Y from union_subset (hab.trans subset_union_left) hx) hd
  unfold siteInfo
  rw [← union_assoc,← union_assoc]
  linarith

theorem info_domination (hs : Submodular h) {j : Finset G → ℝ}
    (ht : ∀ A, IsLUB (infoSet h A Set.univ) (j A))
    (A B : Finset G) (hab : A ⊆ B) (U V : Set G) (huv : U ⊆ V)
    (hgap : ∀ x ∈ B \ A, x ∉ V \ U) :
    infoCut h A V - infoCut h A U ≤ infoCut h B V - infoCut h B U := by
  suffices infoCut h A V ≤ infoCut h A U + infoCut h B V - infoCut h B U by linarith
  apply (info_lub h ht A V).2
  rintro _ ⟨F,hf,hv,rfl⟩
  suffices infoCut h B U ≤ infoCut h A U + infoCut h B V - siteInfo h A F by linarith
  apply (info_lub h ht B U).2
  rintro _ ⟨K,hk,hu,rfl⟩
  classical
  let X := (F.filter (· ∈ U)) ∪ K
  let Y := X \ B
  let W := F.filter (· ∉ U)
  have hx : Disjoint A X := disjoint_union_right.mpr
    ⟨hf.mono_right (filter_subset _ _),hk.mono_left hab⟩
  have hxu : (↑X : Set G) ⊆ U := by
    intro x h
    exact (mem_union.mp h).elim (fun hx => (mem_filter.mp hx).2) (fun hk => hu hk)
  have hw : Disjoint W (B ∪ Y) := by
    apply disjoint_left.mpr
    intro x hx' hxy
    obtain ⟨hxf,hno⟩ := mem_filter.mp hx'
    rcases mem_union.mp hxy with hxb|hy
    · exact hgap x (mem_sdiff.mpr ⟨hxb,fun hxa => disjoint_left.mp hf hxa hxf⟩) ⟨hv hxf,hno⟩
    · exact hno (hxu (mem_sdiff.mp hy).1)
  have hmid := info_increment h hs hab (show Y ⊆ X from sdiff_subset)
    (show X ⊆ B ∪ Y by unfold Y; grind) hw
  have h₁ := info_monotone h hs A (show F ⊆ X ∪ W by unfold X W; grind)
    (disjoint_union_right.mpr ⟨hx,hf.mono_right (filter_subset _ _)⟩)
  have h₂ := info_monotone h hs B (show K ⊆ Y by
    intro x hx'
    exact mem_sdiff.mpr ⟨mem_union_right _ hx',fun hb => disjoint_left.mp hk hb hx'⟩)
    disjoint_sdiff
  have h₃ : siteInfo h A X ≤ infoCut h A U := (info_lub h ht A U).1 ⟨X,hx,hxu,rfl⟩
  have h₄ : siteInfo h B (Y ∪ W) ≤ infoCut h B V := by
    refine (info_lub h ht B V).1 ⟨_,disjoint_union_right.mpr
      ⟨disjoint_sdiff,hw.symm.mono_left subset_union_left⟩,?_,rfl⟩
    intro x hx'
    exact (mem_union.mp hx').elim (fun y => huv (hxu (mem_sdiff.mp y).1))
      (fun w => hv (mem_filter.mp w).1)
  linarith

end
end Entropy
