import Entropy.Matrix.Slices
import Entropy.Matrix.TensorWord

namespace Entropy
open Matrix Finset
noncomputable section
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (s : SiteUnits G I T)

omit [Fintype I] [DecidableEq I] in
theorem disjoint_words {A B : Finset G} (hd : Disjoint A B) (i j : Config A I) (k l : Config B I) :
    Commute (tensorWord s i j) (tensorWord s k l) := by
  symm
  apply noncommProd_commute
  intro g hg
  symm
  apply noncommProd_commute
  intro h hh
  rw [wordEntry,wordEntry,dif_pos hg,dif_pos hh]
  exact s.comm g h (fun e => disjoint_left.mp hd hg (e.symm ▸ hh)) _ _ _ _

variable (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
  (ω : T →L[ℂ] ℂ) (q : I → ℂ)

include hj in
theorem word_commutes_block {A B : Finset G} (hd : Disjoint A B) (k l : Config B I)
    (X : Matrix (Config A I) (Config A I) ℂ) : Commute (tensorWord s k l) (j A X) := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [map_zero]; exact Commute.zero_right _
  | h_add x y hx hy => rw [map_add]; exact hx.add_right hy
  | h_std_basis a b c =>
    have he : j A (single a b c) = c • tensorWord s a b := by
      rw [← hj,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he]
    exact (disjoint_words s hd a b k l).symm.smul_right _

def configMass {A : Finset G} (i : Config A I) := ∏ g : A, q (i g)

omit [Fintype I] [DecidableEq I] in
theorem mass_split {A B C : Finset G} (hd : Disjoint A B) (he : A ∪ B = C)
    (x : Config A I) (y : Config B I) :
    configMass q (mergeConfig hd he (x,y)) = configMass q x * configMass q y := by
  subst C
  let z := mergeConfig hd rfl (x,y)
  let b := fun g => if h : g ∈ A ∪ B then q (z ⟨g,h⟩) else 1
  have ht : configMass q z = ∏ g ∈ A ∪ B, b g := by
    rw [← prod_attach]
    unfold configMass
    apply prod_congr attach_eq_univ.symm
    intro i _
    simp only [b,dif_pos i.property]
  rw [ht,prod_union hd]
  congr 1
  · rw [← prod_attach]
    apply prod_congr attach_eq_univ
    intro i _
    rw [show b i.val = _ from dif_pos (mem_union_left B i.property)]
    exact congrArg q (merge_left hd rfl x y _ i.property)
  · rw [← prod_attach]
    apply prod_congr attach_eq_univ
    intro i _
    rw [show b i.val = _ from dif_pos (mem_union_right A i.property)]
    exact congrArg q (merge_right hd rfl x y ⟨i.val,mem_union_right A i.property⟩ i.property)

include hj in
theorem separated_dense
    (ht : ∀ (A B : Finset G), A ⊆ B → (j A).range ≤ (j B).range)
    (hd : Dense (⋃ A, Set.range (j A)))
    (hp : ∀ A (i k : Config A I), ω (tensorWord s i k) =
      if i = k then configMass q i else 0)
    (A : Finset G) :
    Dense (Submodule.span ℂ (separatedWords (j A) ω (configMass q)) : Set T) := by
  apply hd.mono
  intro x hx
  obtain ⟨B,hx⟩ := Set.mem_iUnion.mp hx
  let C := B \ A
  have h : Disjoint A C := disjoint_sdiff
  have hb : B ⊆ A ∪ C := by unfold C; grind
  obtain ⟨X,hX⟩ := ht B (A ∪ C) hb hx
  change j (A ∪ C) X = x at hX
  rw [← hX]
  clear hX
  let P := Submodule.span ℂ (separatedWords (j A) ω (configMass q))
  change j (A ∪ C) X ∈ P
  induction X using Matrix.induction_on' with
  | h_zero => rw [map_zero]; exact P.zero_mem
  | h_add x y hx hy => rw [map_add]; exact P.add_mem hx hy
  | h_std_basis i k z =>
    have he : j (A ∪ C) (single i k z) = z • tensorWord s i k := by
      rw [← hj,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he]
    apply P.smul_mem
    apply Submodule.subset_span
    obtain ⟨⟨a,b⟩,rfl⟩ := (mergeConfig h rfl).surjective i
    obtain ⟨⟨c,d⟩,rfl⟩ := (mergeConfig h rfl).surjective k
    refine ⟨a,c,tensorWord s b d,?_,word_commutes_block s j hj h b d,?_⟩
    · rw [hj,word_split]
    intro u v
    rw [hj,← word_split s h rfl,hp,hp,mass_split]
    simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases h₁ : u = v <;> by_cases h₂ : b = d <;> simp [h₁,h₂]

end
end Entropy
