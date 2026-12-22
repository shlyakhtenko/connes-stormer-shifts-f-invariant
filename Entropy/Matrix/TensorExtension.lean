import Entropy.Matrix.Dense
import Mathlib.Analysis.CStarAlgebra.Hom

namespace Entropy
noncomputable section
variable {G : Type} [Group G] {T M : AlgebraData} (S : TensorSystem G T)
  (u : ∀ A, S.block A →⋆ₐ[ℂ] M)
  (hu : ∀ A B (h : A ⊆ B) x, u B (includeBlock S h x) = u A x)

def localElements := ⋃ A, Set.range (S.incl A)

theorem local_pair (x y : localElements S) :
    ∃ A, ∃ a b : S.block A, S.incl A a = x.val ∧ S.incl A b = y.val := by
  classical
  obtain ⟨A,a,ha⟩ := Set.mem_iUnion.mp x.property
  obtain ⟨B,b,hb⟩ := Set.mem_iUnion.mp y.property
  refine ⟨A ∪ B,includeBlock S Finset.subset_union_left a,
    includeBlock S Finset.subset_union_right b,?_,?_⟩
  · rwa [includeBlock_apply]
  · rwa [includeBlock_apply]

include hu in
theorem local_extension :
    ∃ f : T → M, Continuous f ∧ ∀ A x, f (S.incl A x) = u A x := by
  classical
  have hd : Dense (localElements S) := S.dense
  have ex (x : localElements S) : ∃ A, ∃ a, S.incl A a = x.val :=
    Set.mem_iUnion.mp x.property
  choose A a ha using ex
  let F := fun x => u (A x) (a x)
  have hF (x : localElements S) (B) (b : S.block B) (hb : S.incl B b = x.val) :
      F x = u B b := by
    let C := A x ∪ B
    have h₁ : A x ⊆ C := Finset.subset_union_left
    have h₂ : B ⊆ C := Finset.subset_union_right
    have he : includeBlock S h₁ (a x) = includeBlock S h₂ b := by
      apply S.embeds C
      rw [includeBlock_apply,includeBlock_apply,ha,hb]
    unfold F
    rw [← hu _ C h₁,← hu B C h₂,he]
  have hl : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    obtain ⟨B,b,c,hb,hc⟩ := local_pair S x y
    rw [hF x B b hb,hF y B c hc,Subtype.dist_eq,← hb,← hc,dist_eq_norm,dist_eq_norm,
      ← map_sub,← map_sub,NonUnitalStarAlgHom.norm_map _ (S.embeds B)]
    simpa using (show ‖u B (b - c)‖ ≤ ‖b - c‖ from
      channel_contraction (homChannel (A := (S.block B).toAlgebraData) (B := M) (u B)) _)
  refine ⟨hd.extend F,(hd.uniformContinuous_extend hl.uniformContinuous).continuous,?_⟩
  intro B b
  let x : localElements S := ⟨S.incl B b,Set.mem_iUnion.mpr ⟨B,b,rfl⟩⟩
  exact (hd.extend_of_ind hl.uniformContinuous x).trans (hF x B b rfl)

include hu in
theorem tensor_extension :
    ∃ f : T →⋆ₐ[ℂ] M, ∀ A x, f (S.incl A x) = u A x := by
  obtain ⟨f,hf,h⟩ := local_extension S u hu
  have hd : Dense (localElements S) := S.dense
  have halg (z : ℂ) : f (algebraMap ℂ T z) = algebraMap ℂ M z := by
    simpa only [AlgHomClass.commutes] using h ∅ (algebraMap ℂ (S.block ∅) z)
  refine ⟨{ toFun := f
            map_zero' := by simpa using halg 0
            map_one' := by simpa using halg 1
            commutes' := halg
            map_add' := ?_
            map_mul' := ?_
            map_star' := ?_ },h⟩
  · refine hd.denseRange_val.induction_on₂ (p := fun x y => f (x * y) = f x * f y)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    obtain ⟨B,b,c,hb,hc⟩ := local_pair S x y
    rw [← hb,← hc,← map_mul,h,h,h,map_mul]
  · refine hd.denseRange_val.induction_on₂ (p := fun x y => f (x + y) = f x + f y)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    obtain ⟨B,b,c,hb,hc⟩ := local_pair S x y
    rw [← hb,← hc,← map_add,h,h,h,map_add]
  · intro x
    refine hd.denseRange_val.induction_on (p := fun y => f (star y) = star (f y)) x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y
    obtain ⟨A,a,ha⟩ := Set.mem_iUnion.mp y.property
    rw [← ha,← map_star,h,h,map_star]

theorem tensor_hom_ext (f g : T →⋆ₐ[ℂ] M)
    (hs : ∀ i x, f (S.site i x) = g (S.site i x)) : f = g := by
  have hd : Dense (localElements S) := S.dense
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  ext x
  refine hd.denseRange_val.induction_on (p := fun y => f y = g y) x (isClosed_eq hf hg) ?_
  intro y
  obtain ⟨A,a,ha⟩ := Set.mem_iUnion.mp y.property
  have hy : y.val ∈ (S.incl A).range := ⟨a,ha⟩
  rw [S.generated] at hy
  suffices e : ∀ z ∈ StarAlgebra.adjoin ℂ (⋃ i ∈ A, Set.range (S.site i)), f z = g z from e _ hy
  intro z hz
  induction hz using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,_,b,rfl⟩ := Set.mem_iUnion₂.mp hx
    exact hs i b
  | algebraMap z => rw [AlgHomClass.commutes,AlgHomClass.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | star x _ hx => rw [map_star,map_star,hx]

theorem tensor_equivariant (f : T →⋆ₐ[ℂ] M) (α : G →* (M ≃⋆ₐ[ℂ] M))
    (hs : ∀ g i x, f (S.site (g * i) x) = α g (f (S.site i x))) (g : G) (x : T) :
    f (S.shift g x) = α g (f x) := by
  have h := tensor_hom_ext S (f.comp (S.shift g))
    ((α g : M →⋆ₐ[ℂ] M).comp f) (fun i y => by
      change f (S.shift g (S.site i y)) = α g (f (S.site i y))
      rw [S.shifted,hs])
  exact DFunLike.congr_fun h x

end
end Entropy
