import Entropy.Matrix.CenterSampling

namespace Entropy
open Matrix Finset
noncomputable section
variable {I G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  (ω : T →L[ℂ] ℂ) (q : I → ℂ)
  (hp : ∀ A (i k : Config A I),
    ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass q i else 0)

include hp in
theorem independent_blocks {A B : Finset G} (h : Disjoint A B)
    {x y : T} (hx : x ∈ (S.incl A).range) (hy : y ∈ (S.incl B).range) :
    ω (x * y) = ω x * ω y := by
  let s := localUnits S.site S.commute (baseHom S b)
  have he (i k : Config A I) (j l : Config B I) :
      ω (tensorWord s i k * tensorWord s j l) =
        ω (tensorWord s i k) * ω (tensorWord s j l) := by
    rw [← word_split s h rfl,hp,hp,hp,mass_split]
    simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases h₁ : i = k <;> by_cases h₂ : j = l <;> simp [h₁,h₂]
  obtain ⟨w,hw⟩ := full_block_equiv S b A
  obtain ⟨v,hv⟩ := full_block_equiv S b B
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := hy
  obtain ⟨X,rfl⟩ := w.surjective a
  obtain ⟨Y,rfl⟩ := v.surjective c
  change ω (S.incl A (w X) * S.incl B (v Y)) = ω (S.incl A (w X)) * ω (S.incl B (v Y))
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Z hX hZ => simp only [map_add,add_mul,hX,hZ]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,hw,smul_mul_assoc,map_smul,map_smul,smul_mul_assoc]
    apply congrArg (fun a : ℂ => z • a)
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add Y Z hY hZ => simp only [map_add,mul_add,hY,hZ]
    | h_std_basis j l t =>
      have ht : single j l t = t • single j l (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [ht,map_smul,map_smul,hv,mul_smul_comm,map_smul,map_smul,mul_smul_comm,he]

include hp in
omit [Nontrivial T] [Nonempty I] in
theorem diagonal_site_state (g : G) (X : Matrix I I ℂ) :
    ω (S.site g (b X)) = ∑ i, q i * X i i := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp only [map_add,hX,hY,Matrix.add_apply,mul_add,sum_add_distrib]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    have h := hp {g} (fun _ => i) (fun _ => k)
    letI : Unique (↥({g} : Finset G)) :=
      { default := ⟨g,by simp⟩
        uniq := fun t => Subtype.ext (mem_singleton.mp t.property) }
    have he : (fun _ : ↥({g} : Finset G) => i) = (fun _ => k) ↔ i = k :=
      ⟨fun ht => congrFun ht default,fun ht => by rw [ht]⟩
    simp only [tensorWord,Finset.noncommProd_singleton,wordEntry,dif_pos (mem_singleton_self g),
      he,configMass,Fintype.prod_unique] at h
    change ω (S.site g (b (single i k 1))) = _ at h
    rw [sum_eq_single i]
    · conv_lhs => rw [hz,map_smul,map_smul,map_smul,h]
      by_cases e : i = k
      · subst k; simp [mul_comm]
      · simp [e,Ne.symm e]
    · intro j _ hj; simp [Ne.symm hj]
    · simp

include hp in
theorem product_site_state (h1 : ω 1 = 1) (A : Finset G) (X : G → Matrix I I ℂ) :
    ω (A.noncommProd (fun g => S.site g (b (X g)))
      (fun i _ j _ hij => S.commute i j hij _ _)) =
      ∏ g ∈ A, ∑ i, q i * X g i i := by
  have hm (B : Finset G) (g : G) (hg : g ∈ B) :
      S.site g (b (X g)) ∈ (S.incl B).range :=
    ⟨localSite S B g _,(local_site_apply S B g _).trans (if_pos hg)⟩
  induction A using Finset.induction_on with
  | empty => simp [h1]
  | @insert g A hg ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hg,prod_insert hg]
    have ht : A.noncommProd (fun i => S.site i (b (X i)))
        (fun i _ j _ hij => S.commute i j hij _ _) ∈ (S.incl A).range :=
      noncommProd_induction A _ _ (fun x => x ∈ (S.incl A).range)
        (fun _ _ => (S.incl A).range.mul_mem) (S.incl A).range.one_mem (hm A)
    rw [independent_blocks S b ω q hp (disjoint_singleton_left.mpr hg)
      (hm {g} g (mem_singleton_self g)) ht,ih,diagonal_site_state S b ω q hp]

end
end Entropy
