import Entropy.Tree.InformationCuts

namespace Entropy
open Filter Topology FreeGroup Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (h k j : Finset (FreeGroup ι) → ℝ)
  (ht : ∀ A, IsLUB (infoSet h A Set.univ) (j A))
  (kt : ∀ A, IsLUB (infoSet k A Set.univ) (j A))
  (weak : ∀ A U V, Disjoint A U → Disjoint A V → Disjoint U V →
    siteInfo h A U + siteInfo k A V ≤ j A)

omit [Fintype ι] in
theorem info_translate (hi : ∀ i A, h (leftSet (of i) A) = h A)
    (i : ι) (A : Finset (FreeGroup ι)) (U : Set (FreeGroup ι)) :
    infoCut h (leftSet (of i) A) U = infoCut h A ((fun x => of i * x) ⁻¹' U) := by
  have he (F : Finset (FreeGroup ι)) :
      siteInfo h (leftSet (of i) A) (leftSet (of i) F) = siteInfo h A F := by
    have hu : leftSet (of i) A ∪ leftSet (of i) F = leftSet (of i) (A ∪ F) :=
      (Finset.map_union _ _).symm
    rw [siteInfo,hu,hi,hi,hi,siteInfo]
  unfold infoCut
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨F,hf,hu,rfl⟩
    let K := F.map (shift i).symm.toEmbedding
    have hk : leftSet (of i) K = F := by
      ext x
      simp only [leftSet,K,shift,mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
    rw [← hk] at hf hu ⊢
    refine ⟨K,(Finset.disjoint_map _).mp hf,?_,(he K).symm⟩
    intro x hx
    exact hu (mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨F,hf,hu,rfl⟩
    refine ⟨leftSet (of i) F,(Finset.disjoint_map _).mpr hf,?_,he F⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact hu hy

include ht in
theorem info_upper_limit (A : Finset (FreeGroup ι)) (l : ℕ) :
    Tendsto (fun n => cutMass (infoCut h) A n l) atTop (𝓝 (j A)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨_,⟨F,hf,_,rfl⟩,he,_⟩ := (ht A).exists_between hb
    have ha : ∀ᶠ n : ℤ in atTop, ∀ x ∈ F, x ∈ wordCut n l := by
      apply (eventually_all_finset F).mpr
      intro x _
      exact (eventually_gt_atTop (turn x.toWord)).mono fun _ hn => Or.inl hn
    exact ha.mono fun n hn => he.trans_le ((info_lub h ht A (wordCut n l)).1
      ⟨F,hf,fun x hx => hn x hx,rfl⟩)
  · intro b hb
    apply Eventually.of_forall
    intro n
    apply lt_of_le_of_lt _ hb
    apply (info_lub h ht A (wordCut n l)).2
    rintro _ ⟨F,hf,_,rfl⟩
    exact (ht A).1 ⟨F,hf,Set.subset_univ _,rfl⟩

include ht kt weak in
theorem info_lower_limit (h0 : h ∅ = 0) (A : Finset (FreeGroup ι)) (l : ℕ) :
    Tendsto (fun n => cutMass (infoCut h) A n l) atBot (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le ((info_lub h ht A (wordCut n l)).1
      ⟨∅,by simp,by simp,by simp [siteInfo,h0]⟩)
  · intro b hb
    obtain ⟨_,⟨V,hv,_,rfl⟩,he,_⟩ := (kt A).exists_between (sub_lt_self _ hb)
    have ha : ∀ᶠ n : ℤ in atBot, ∀ x ∈ V, x ∉ wordCut n l := by
      apply (eventually_all_finset V).mpr
      intro x _
      filter_upwards [eventually_lt_atBot (turn x.toWord)] with n hn
      simp only [wordCut,Set.mem_setOf_eq]
      omega
    filter_upwards [ha] with n hn
    refine lt_of_le_of_lt (b := j A - siteInfo k A V) ?_ (by linarith)
    apply (info_lub h ht A (wordCut n l)).2
    rintro _ ⟨F,hf,hu,rfl⟩
    exact le_sub_iff_add_le.mpr (weak _ _ _ hf hv
      (disjoint_left.mpr fun x hx hy => hn x hy (hu hx)))

theorem complementary_tree (hs : Submodular h) (ks : Submodular k) (h0 : h ∅ = 0)
    (hi : ∀ i A, h (leftSet (of i) A) = h A) (ki : ∀ i A, k (leftSet (of i) A) = k A)
    (hfull : ∀ A, IsLUB (infoSet h A Set.univ) (h A + k A))
    (kfull : ∀ A, IsLUB (infoSet k A Set.univ) (h A + k A))
    (hw : ∀ A U V, Disjoint A U → Disjoint A V → Disjoint U V →
      siteInfo h A U + siteInfo k A V ≤ h A + k A) :
    (∀ r, 0 ≤ F shift (fun A => h A + k A) (ball ι r)) ∧
      f h ≠ ⊥ ∧ f k ≠ ⊥ ∧ 0 ≤ f h + f k := by
  let j := fun A => h A + k A
  have hb (r : ℕ) : 0 ≤ F shift j (ball ι r) :=
    cut_cover_nonnegative (infoCut h) (info_cut_mono h hfull) (info_translate h hi)
      (info_domination h hs hfull) r j (info_lower_limit h k j hfull kfull hw h0)
      (info_upper_limit h j hfull)
  have he (r : ℕ) : 0 ≤ F shift h (ball ι r) + F shift k (ball ι r) := by
    have hx := hb r
    simp only [F,j,sum_add_distrib,mul_add] at hx ⊢
    linarith
  have hh : f h ≠ ⊤ := by rw [f_ball hs hi]; exact infValue_ne_top _
  have hk : f k ≠ ⊤ := by rw [f_ball ks ki]; exact infValue_ne_top _
  have hl := (EReal.continuousAt_add (p := (f h,f k)) (.inl hh) (.inr hk)).tendsto.comp
    ((ball_limit hs hi).prodMk_nhds (ball_limit ks ki))
  have hsum : 0 ≤ f h + f k := by
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro r
    change 0 ≤ (F shift h (ball ι r) : EReal) + (F shift k (ball ι r) : EReal)
    rw [← EReal.coe_add,← EReal.coe_zero]
    exact EReal.coe_le_coe_iff.mpr (he r)
  refine ⟨hb,?_,?_,hsum⟩
  · intro hbot
    rw [hbot,EReal.bot_add] at hsum
    exact (show (⊥ : EReal) < 0 by simp).not_ge hsum
  · intro hbot
    rw [hbot,add_comm,EReal.bot_add] at hsum
    exact (show (⊥ : EReal) < 0 by simp).not_ge hsum

end
end Entropy
