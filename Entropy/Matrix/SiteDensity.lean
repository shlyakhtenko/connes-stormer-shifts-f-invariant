import Entropy.Matrix.SSA
import Entropy.Tree.Finite

namespace Entropy
open Finset Matrix
noncomputable section
variable {G : Type} [DecidableEq G]
  {D : Finset G → Type} [∀ U, Fintype (D U)] [∀ U, DecidableEq (D U)]

/-- Coordinates for disjoint tensor factors, with consistent partial traces. -/
structure SiteDensity (D : Finset G → Type) [∀ U, Fintype (D U)] where
  state : ∀ U, Density (D U)
  split : ∀ {A B C : Finset G}, Disjoint A B → A ∪ B = C → D A × D B ≃ D C
  left : ∀ {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C),
    marginalA (relabel (split h e) (state C)) = state A
  right : ∀ {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C),
    marginalB (relabel (split h e) (state C)) = state B
  assoc : ∀ {A B C U V W : Finset G}
    (hab : Disjoint A B) (hbc : Disjoint B C) (huc : Disjoint U C) (hav : Disjoint A V)
    (eab : A ∪ B = U) (ebc : B ∪ C = V) (euc : U ∪ C = W) (eav : A ∪ V = W)
    (a : D A) (b : D B) (c : D C),
    split huc euc (split hab eab (a,b),c) = split hav eav (a,split hbc ebc (b,c))

def siteEntropy (s : SiteDensity D) (U : Finset G) := vonEntropy (s.state U)

theorem site_submodular (s : SiteDensity D) : Submodular (siteEntropy s) := by
  intro U V
  let A := U \ V
  let B := U ∩ V
  let C := V \ U
  have hab : Disjoint A B := by simp [A,B,Finset.disjoint_left]; grind
  have hbc : Disjoint B C := by simp [B,C,Finset.disjoint_left]; grind
  have huc : Disjoint U C := by simp [C,Finset.disjoint_left]; grind
  have hav : Disjoint A V := by simp [A,Finset.disjoint_left]
  have eab : A ∪ B = U := by ext; simp [A,B]; tauto
  have ebc : B ∪ C = V := by ext; simp [B,C]; tauto
  have euc : U ∪ C = U ∪ V := by ext; simp [C]
  have eav : A ∪ V = U ∪ V := by ext; simp [A]
  let f := s.split hab eab
  let g := s.split hbc ebc
  let e := (Equiv.prodCongr (Equiv.refl (D A)) g).trans (s.split hav eav)
  let ρ := relabel e (s.state (U ∪ V))
  have hV : marginalB ρ = relabel g (s.state V) := by
    rw [← s.right hav eav]
    apply density_ext
    ext i j
    simp only [marginalB_entry,ρ,relabel,submatrix_apply]
    rfl
  have hB : singleB ρ = s.state B := by
    rw [singleB,hV]
    exact s.left hbc ebc
  have hU : pairAB ρ = relabel f (s.state U) := by
    rw [← s.left huc euc]
    apply density_ext
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [pairAB,marginalA_entry,ρ,relabel,submatrix_apply]
    apply Finset.sum_congr rfl
    intro m _
    change (s.state _).matrix (s.split hav eav (i,g (j,m))) (s.split hav eav (k,g (l,m))) = _
    rw [← s.assoc hab hbc huc hav eab ebc euc eav i j m,
      ← s.assoc hab hbc huc hav eab ebc euc eav k l m]

  have h := strong_subadditivity ρ
  rw [hB,hU,hV,relabel_entropy,relabel_entropy] at h
  unfold ρ at h
  rw [relabel_entropy] at h
  exact h

theorem site_invariance (s : SiteDensity D) (g : G ≃ G)
    (h : ∀ U, ∃ e : D U ≃ D (U.map g.toEmbedding),
      relabel e (s.state (U.map g.toEmbedding)) = s.state U) (U : Finset G) :
    siteEntropy s (U.map g.toEmbedding) = siteEntropy s U := by
  obtain ⟨e,he⟩ := h U
  unfold siteEntropy
  rw [← relabel_entropy e,he]

end
end Entropy
