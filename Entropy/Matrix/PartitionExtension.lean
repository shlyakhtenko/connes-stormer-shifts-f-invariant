import Entropy.Matrix.WordSites

namespace Entropy
open Matrix Finset
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] {T M : AlgebraData}
  (S : TensorSystem G T)

theorem block_hom_ext (A : Finset G) (f k : S.block A →⋆ₐ[ℂ] M)
    (h : ∀ g ∈ A, ∀ x, f (localSite S A g x) = k (localSite S A g x)) : f = k := by
  ext x
  have hx : S.incl A x ∈ (S.incl A).range := ⟨x,rfl⟩
  rw [S.generated] at hx
  have aux (z) (hz : z ∈ StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (S.site g))) :
      ∃ y, S.incl A y = z ∧ f y = k y := by
    induction hz using StarAlgebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨g,hg,b,rfl⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨_,(local_site_apply S A g b).trans (if_pos hg),h g hg b⟩
    | algebraMap z =>
      exact ⟨algebraMap ℂ (S.block A) z,AlgHomClass.commutes _ _,by
        rw [AlgHomClass.commutes,AlgHomClass.commutes]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨b,rfl,hb⟩ := hy
      exact ⟨a+b,map_add _ _ _,by rw [map_add,map_add,ha,hb]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,rfl,ha⟩ := hx
      obtain ⟨b,rfl,hb⟩ := hy
      exact ⟨a*b,map_mul _ _ _,by rw [map_mul,map_mul,ha,hb]⟩
    | star x _ hx =>
      obtain ⟨a,rfl,ha⟩ := hx
      exact ⟨star a,map_star _ _,by rw [map_star,map_star,ha]⟩
  obtain ⟨y,hy,he⟩ := aux _ hx
  rwa [← S.embeds A hy]

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  (a : LabelPartition K S.base.toAlgebraData)
  (hs : Function.Surjective (labelChannel a))
  (hd : Fintype.card (PairsOf (id : K → K)) = Module.finrank ℂ S.base)
  (b : ∀ A : Finset G, LabelPartition (Config A K) M)
  (P : G → K → M) (hp : ∀ A g (hg : g ∈ A) i w,
      P g i * (b A).atom w = if i = w ⟨g,hg⟩ then (b A).atom w else 0)

include hp hs hd in
theorem partition_extension :
    ∃ (φ : T →⋆ₐ[ℂ] M)
      (t : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A K)),
      (∀ A i j, S.incl A ((t A).project (Matrix.single i j 1)) =
        tensorWord (localUnits S.site S.commute (labelChannel a)) i j) ∧
      (∀ A y, φ (S.incl A ((t A).project y)) = labelChannel (b A) y) ∧
      ∀ g i, φ (S.site g (a.atom i)) = P g i := by
  choose f t hv ht hf using fun A => local_partition_map S a A hs hd (b A) P (hp A)
  have hc (A B : Finset G) (h : A ⊆ B) (x : S.block A) :
      f B (includeBlock S h x) = f A x := by
    suffices he : (f B).comp (includeBlock S h) = f A from DFunLike.congr_fun he x
    apply block_hom_ext
    intro g hg y
    have hi : includeBlock S h (localSite S A g y) = localSite S B g y := by
      apply S.embeds B
      rw [includeBlock_apply,local_site_apply,local_site_apply,if_pos hg,if_pos (h hg)]
    change f B (includeBlock S h _) = _
    rw [hi]
    obtain ⟨Z,rfl⟩ := hs y
    have hl (U : Finset G) (hu : g ∈ U) :
        f U (localSite S U g (labelChannel a Z)) = ∑ i, Z i i • P g i := by
      have eq : localSite S U g (labelChannel a Z) =
          ∑ i, Z i i • localSite S U g (a.atom i) := by
        apply S.embeds U
        rw [local_site_apply,if_pos hu,label_apply,map_sum,map_sum]
        simp only [map_smul,local_site_apply,if_pos hu]
      rw [eq,map_sum]
      simp only [map_smul,hf U g hu]
    rw [hl B (h hg),hl A hg]
  obtain ⟨φ,hφ⟩ := tensor_extension S f hc
  refine ⟨φ,t,hv,fun A y => (hφ A _).trans (ht A y),?_⟩
  intro g i
  have hg : g ∈ ({g} : Finset G) := mem_singleton_self g
  have e := hφ {g} (localSite S {g} g (a.atom i))
  rwa [local_site_apply,if_pos hg,hf _ _ hg] at e

omit [Nonempty K] [DecidableEq G] in
include hs in
theorem partition_equivariant (α : G →* (M ≃⋆ₐ[ℂ] M))
    (φ : T →⋆ₐ[ℂ] M) (hφ : ∀ g i, φ (S.site g (a.atom i)) = P g i)
    (ha : ∀ g h i, P (g * h) i = α g (P h i)) (g : G) (x : T) :
    φ (S.shift g x) = α g (φ x) := by
  apply tensor_equivariant S φ α _ g x
  intro k l z
  obtain ⟨Z,rfl⟩ := hs z
  rw [label_apply]
  simp only [map_sum,map_smul,hφ,ha]

end
end Entropy
