import Entropy.Matrix.ConditionedSites

namespace Entropy
open VonNeumannAlgebra FreeGroup
noncomputable section
set_option maxHeartbeats 650000
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] (W : G → VonNeumannAlgebra H)
  (C : Finset G → VonNeumannAlgebra H → ℝ) {scope : VonNeumannAlgebra H → Prop} (laws : SiteEntropyLaws W C scope)
  (P Q : VonNeumannAlgebra H)
  (hP : P = (Q ⊔ sitesJoin W Set.univ).commutant)
  (hQ : Q = (P ⊔ sitesJoin W Set.univ).commutant)

include hP in
omit [DecidableEq G] in
theorem complementary_commutes : P ≤ (sitesJoin W Set.univ).commutant := by
  rw [hP]
  exact vn_commute_mono le_sup_right

variable (hsP : scope P) (hsQ : scope Q)

include laws hP hQ hsP in
theorem complementary_mass (A : Finset G) :
    IsLUB (infoSet (fun F => C F P) A Set.univ) (C A P + C A Q) := by
  have hp := complementary_commutes W P Q hP
  let U := (↑A : Set G)ᶜ
  have hd : Disjoint (↑A : Set G) U := disjoint_compl_right
  have he : infoSet (fun F => C F P) A Set.univ = infoSet (fun F => C F P) A U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨F,hf,_,rfl⟩
      exact ⟨F,hf,fun x hx hx' => Finset.disjoint_left.mp hf hx' hx,rfl⟩
    · rintro _ ⟨F,hf,_,rfl⟩
      exact ⟨F,hf,Set.subset_univ _,rfl⟩
  have hv := laws.dual A _ (condition_disjoint W C laws P hp hd)
  rw [sup_assoc,← sitesJoin_union,show U ∪ (↑A : Set G) = Set.univ from Set.compl_union_self _,
    ← hQ] at hv
  rw [he,show C A P + C A Q = C A P - C A (P ⊔ sitesJoin W U) by linarith]
  exact conditioned_exhaustion W C laws P hp hsP A U hd

include laws hP hQ hsP hsQ in
theorem complementary_weak (A U V : Finset G) (hu : Disjoint A U) (hv : Disjoint A V)
    (hd : Disjoint U V) :
    siteInfo (fun F => C F P) A U + siteInfo (fun F => C F Q) A V ≤ C A P + C A Q := by
  have hp := complementary_commutes W P Q hP
  have hq := complementary_commutes W Q P hQ
  have hx := laws.dual A (P ⊔ sitesJoin W U)
    (condition_disjoint W C laws P hp (Finset.disjoint_coe.mpr hu))
  have hsub : Q ⊔ sitesJoin W V ≤ (P ⊔ sitesJoin W U ⊔ sitesJoin W A).commutant := by
    apply sup_le
    · rw [hQ,sup_assoc,← sitesJoin_union]
      exact vn_commute_mono (sup_le_sup le_rfl (sitesJoin_mono W (Set.subset_univ _)))
    · apply vn_commute_flip
      apply sup_le
      · exact condition_disjoint W C laws P hp (Finset.disjoint_coe.mpr hd.symm)
      · exact sitesJoin_commute W laws.commute (Finset.disjoint_coe.mpr hv)
  have hmono := laws.antitone A _ _ hsub (vn_commute_mono le_sup_right)
  rw [site_information_formula W C laws P hp hsP A U hu,site_information_formula W C laws Q hq hsQ A V hv]
  linarith

theorem scoped_conditioned_tree {ι : Type} [DecidableEq ι] [Fintype ι]
    (W : FreeGroup ι → VonNeumannAlgebra H) (C : Finset (FreeGroup ι) → VonNeumannAlgebra H → ℝ)
    {scope : VonNeumannAlgebra H → Prop} (laws : SiteEntropyLaws W C scope) (P Q : VonNeumannAlgebra H)
    (hP : P = (Q ⊔ sitesJoin W Set.univ).commutant)
    (hQ : Q = (P ⊔ sitesJoin W Set.univ).commutant)
    (hsP : scope P) (hsQ : scope Q)
    (hi : ∀ g A, C (leftSet g A) P = C A P)
    (hj : ∀ g A, C (leftSet g A) Q = C A Q) :
    (∀ r, 0 ≤ F shift (fun A => C A P + C A Q) (ball ι r)) ∧
      f (fun A => C A P) ≠ ⊥ ∧ f (fun A => C A Q) ≠ ⊥ ∧
      0 ≤ f (fun A => C A P) + f (fun A => C A Q) := by
  refine complementary_tree _ _
    (conditioned_submodular W C laws P (complementary_commutes W P Q hP) hsP)
    (conditioned_submodular W C laws Q (complementary_commutes W Q P hQ) hsQ)
    (laws.empty P) (fun i => hi (of i)) (fun i => hj (of i))
    (complementary_mass W C laws P Q hP hQ hsP) ?_ (complementary_weak W C laws P Q hP hQ hsP hsQ)
  intro A
  rw [add_comm]
  exact complementary_mass W C laws Q P hQ hP hsQ A

theorem conditioned_tree {ι : Type} [DecidableEq ι] [Fintype ι]
    (W : FreeGroup ι → VonNeumannAlgebra H) (C : Finset (FreeGroup ι) → VonNeumannAlgebra H → ℝ)
    (laws : SiteEntropyLaws W C) (P Q : VonNeumannAlgebra H)
    (hP : P = (Q ⊔ sitesJoin W Set.univ).commutant)
    (hQ : Q = (P ⊔ sitesJoin W Set.univ).commutant)
    (hi : ∀ g A, C (leftSet g A) P = C A P)
    (hj : ∀ g A, C (leftSet g A) Q = C A Q) :
    (∀ r, 0 ≤ F shift (fun A => C A P + C A Q) (ball ι r)) ∧
      f (fun A => C A P) ≠ ⊥ ∧ f (fun A => C A Q) ≠ ⊥ ∧
      0 ≤ f (fun A => C A P) + f (fun A => C A Q) :=
  scoped_conditioned_tree W C laws P Q hP hQ trivial trivial hi hj

end
end Entropy
