import Entropy.Matrix.Configurations
namespace Entropy
open Finset Matrix
noncomputable section

variable {G F : Type} [DecidableEq G] {T M : AlgebraData} (s : SiteUnits G F T)
  (g : G ≃ G) (θ : T ≃⋆ₐ[ℂ] T)

def mapSite (A : Finset G) : ↥A ≃ ↥(A.map g.toEmbedding) where
  toFun i := ⟨g i.val,mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  invFun j := ⟨g.symm j.val,mem_map_equiv.mp j.property⟩
  left_inv i := Subtype.ext (g.symm_apply_apply i.val)
  right_inv j := Subtype.ext (g.apply_symm_apply j.val)

def mapConfig (A : Finset G) : Config A F ≃ Config (A.map g.toEmbedding) F :=
  Equiv.arrowCongr (mapSite g A) (Equiv.refl F)

theorem tensorWord_shift (hs : ∀ a i j, s.unit (g a) i j = θ (s.unit a i j))
    (A : Finset G) (x y : Config A F) :
    tensorWord s (mapConfig g A x) (mapConfig g A y) = θ (tensorWord s x y) := by
  have hw (a : G) (ha : a ∈ A) :
      wordEntry s (mapConfig g A x) (mapConfig g A y) (g a) = θ (wordEntry s x y a) := by
    have hm : g a ∈ A.map g.toEmbedding := mem_map.mpr ⟨a,ha,rfl⟩
    simp only [wordEntry,dif_pos hm,dif_pos ha]
    change s.unit (g a) (x ((mapSite g A).symm (mapSite g A ⟨a,ha⟩)))
      (y ((mapSite g A).symm (mapSite g A ⟨a,ha⟩))) = _
    rw [Equiv.symm_apply_apply,hs]
  unfold tensorWord
  rw [Finset.map_noncommProd]
  have hm : (A.map g.toEmbedding).val.map (wordEntry s (mapConfig g A x) (mapConfig g A y)) =
      A.val.map (fun i => θ (wordEntry s x y i)) := by
    rw [Finset.map_val,Multiset.map_map]
    exact Multiset.map_congr rfl hw
  unfold Finset.noncommProd
  simp_rw [hm]

variable [Fintype F] [DecidableEq F]

theorem tensorFamily_shift (hs : ∀ a i j, s.unit (g a) i j = θ (s.unit a i j))
    (inc : ∀ A : Finset G, Channel (fullMatrix (Config A F)) T)
    (hw : ∀ A i j, inc A (single i j 1) = tensorWord s i j)
    (φ : Channel T M) (σ : M ≃⋆ₐ[ℂ] M) (he : ∀ x, φ (θ x) = σ (φ x))
    (A : Finset G) (i j : Config A F) :
    (tensorFamily s inc hw φ).ch (A.map g.toEmbedding)
      (single (mapConfig g A i) (mapConfig g A j) 1) =
      σ ((tensorFamily s inc hw φ).ch A (single i j 1)) := by
  change φ (inc _ (single (mapConfig g A i) (mapConfig g A j) 1)) = σ (φ (inc A (single i j 1)))
  rw [hw,hw,tensorWord_shift s g θ hs,he]

end
end Entropy
