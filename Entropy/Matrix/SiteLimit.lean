import Entropy.Matrix.ConditionedSites

namespace Entropy
open Filter Topology
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] (W : G → VonNeumannAlgebra H)
  (C : Finset G → VonNeumannAlgebra H → ℝ) {scope : VonNeumannAlgebra H → Prop} (laws : SiteEntropyLaws W C scope)
  (N : VonNeumannAlgebra H) (hn : N ≤ (sitesJoin W Set.univ).commutant)

include laws in
theorem conditioning_bounds (A : Finset G) (h : N ≤ (sitesJoin W A).commutant) :
    -C A ⊥ ≤ C A N ∧ C A N ≤ C A ⊥ := by
  have hd := laws.dual A N h
  have hu := laws.antitone A _ _ bot_le (vn_commute_mono (show sitesJoin W A ≤
    N ⊔ sitesJoin W A from le_sup_right))
  exact ⟨by linarith,laws.antitone A _ _ bot_le h⟩

variable (hs : scope N)
include laws hn hs in
theorem site_info_limit (A : Finset G) (U : Set G) (hu : Disjoint (↑A : Set G) U) :
    let d := fun F : Finset U => siteInfo (fun B => C B N) A (F.map (Function.Embedding.subtype _))
    let I := C A N - C A (N ⊔ sitesJoin W U)
    (∀ F, 0 ≤ d F) ∧ Monotone d ∧ Tendsto d atTop (𝓝 I) ∧ I ≤ 2 * C A ⊥ := by
  intro d I
  let e : U ↪ G := Function.Embedding.subtype _
  have hF (F : Finset U) : (↑(F.map e) : Set G) ⊆ U := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have hd (F : Finset U) : Disjoint A (F.map e) :=
    Finset.disjoint_coe.mp (hu.mono_right (hF F))
  have hm : Monotone d := fun _ K h => info_monotone _ (conditioned_submodular W C laws N hn hs)
    A (Finset.map_subset_map.mpr h) (hd K)
  have he : Set.range d = infoSet (fun F => C F N) A U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨F,rfl⟩
      exact ⟨_,hd F,hF F,rfl⟩
    · rintro _ ⟨K,hk,huK,rfl⟩
      let F := K.attach.map (Function.Embedding.subtypeMap (Function.Embedding.refl G)
        (fun x hx => huK hx) : K ↪ U)
      have h : F.map e = K := by
        ext x
        constructor
        · intro hx
          obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
          exact z.property
        · intro hx
          exact Finset.mem_map.mpr ⟨_,Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
      exact ⟨F,congrArg (siteInfo (fun B => C B N) A) h⟩
  have hl : IsLUB (Set.range d) I := by
    rw [he]
    exact conditioned_exhaustion W C laws N hn hs A U hu
  refine ⟨?_,hm,tendsto_atTop_isLUB hm hl,?_⟩
  · intro F
    have hz : d ∅ = 0 := by simp [d,siteInfo,laws.empty]
    exact hz.symm.le.trans (hm (Finset.empty_subset F))
  · have h₁ := (conditioning_bounds W C laws N A (condition_sites W N hn A)).2
    have h₂ := (conditioning_bounds W C laws _ A (condition_disjoint W C laws N hn hu)).1
    unfold I
    linarith

end
end Entropy
