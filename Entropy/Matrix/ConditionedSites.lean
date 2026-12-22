import Entropy.Matrix.SiteJoins
import Entropy.Tree.ComplementaryTree

namespace Entropy
open VonNeumannAlgebra
set_option maxHeartbeats 650000
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] (W : G → VonNeumannAlgebra H)
  (C : Finset G → VonNeumannAlgebra H → ℝ)

/-- Analytic inputs of Lemmas 5.1 and 5.2, restricted to the finite site factors. -/
structure SiteEntropyLaws (scope : VonNeumannAlgebra H → Prop := fun _ => True) : Prop where
  commute : ∀ i k, i ≠ k → W i ≤ (W k).commutant
  empty : ∀ N, C ∅ N = 0
  chain : ∀ A B N, scope N → Disjoint A B → N ≤ (sitesJoin W (↑(A ∪ B : Finset G))).commutant →
    C (A ∪ B) N = C B N + C A (N ⊔ sitesJoin W B)
  antitone : ∀ (A : Finset G) N L, N ≤ L → L ≤ (sitesJoin W A).commutant → C A L ≤ C A N
  exhaustion : ∀ (A : Finset G) (D : Set (VonNeumannAlgebra H)), D.Nonempty → DirectedOn (· ≤ ·) D →
    sSup D ≤ (sitesJoin W A).commutant → IsGLB (C A '' D) (C A (sSup D))
  dual : ∀ (A : Finset G) N, N ≤ (sitesJoin W A).commutant →
    C A N + C A (N ⊔ sitesJoin W A).commutant = 0

variable {scope : VonNeumannAlgebra H → Prop} (laws : SiteEntropyLaws W C scope) (N : VonNeumannAlgebra H)
  (hn : N ≤ (sitesJoin W Set.univ).commutant)

include hn in
omit [DecidableEq G] in
theorem condition_sites (U : Set G) : N ≤ (sitesJoin W U).commutant :=
  hn.trans (vn_commute_mono (sitesJoin_mono W (Set.subset_univ U)))

include hn laws in
theorem condition_disjoint {U V : Set G} (hd : Disjoint U V) :
    N ⊔ sitesJoin W V ≤ (sitesJoin W U).commutant :=
  sup_le (condition_sites W N hn U) (sitesJoin_commute W laws.commute hd.symm)

variable (hs : scope N)

include hn laws hs in
theorem site_information_formula (A B : Finset G) (hd : Disjoint A B) :
    siteInfo (fun F => C F N) A B = C A N - C A (N ⊔ sitesJoin W B) := by
  rw [siteInfo,laws.chain A B N hs hd (condition_sites W N hn _)]
  ring

include hn laws hs in
theorem conditioned_submodular : Submodular (fun F => C F N) := by
  intro A B
  let X := A \ B
  have hx : Disjoint X B := Finset.sdiff_disjoint
  have hi : A ∩ B ⊆ B := Finset.inter_subset_right
  have h₁ := laws.chain X B N hs hx (condition_sites W N hn _)
  have h₂ := laws.chain X (A ∩ B) N hs (hx.mono_right hi) (condition_sites W N hn _)
  have h₃ := laws.antitone X (N ⊔ sitesJoin W (↑(A ∩ B : Finset G))) (N ⊔ sitesJoin W B)
    (sup_le_sup le_rfl (sitesJoin_mono W (Finset.coe_subset.mpr hi)))
    (condition_disjoint W C laws N hn (Finset.disjoint_coe.mpr hx))
  rw [show X ∪ B = A ∪ B by ext; simp only [X,Finset.mem_union,Finset.mem_sdiff]; tauto] at h₁
  rw [show X ∪ (A ∩ B) = A by ext; simp only [X,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto] at h₂
  linarith

include hn laws hs in
theorem conditioned_exhaustion (A : Finset G) (U : Set G) (hd : Disjoint (↑A : Set G) U) :
    IsLUB (infoSet (fun F => C F N) A U) (C A N - C A (N ⊔ sitesJoin W U)) := by
  let d := fun F : {F : Finset G // (↑F : Set G) ⊆ U} => N ⊔ sitesJoin W F.val
  have he : sSup (Set.range d) = N ⊔ sitesJoin W U :=
    (sitesJoin_directed W N U)
  have hne : (Set.range d).Nonempty := ⟨_,⟨⟨∅,by simp⟩,rfl⟩⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range d) := by
    rintro _ ⟨F,rfl⟩ _ ⟨K,rfl⟩
    let B : {F : Finset G // (↑F : Set G) ⊆ U} :=
      ⟨F.val ∪ K.val,by rw [Finset.coe_union]; exact Set.union_subset F.property K.property⟩
    refine ⟨d B,⟨B,rfl⟩,?_,?_⟩
    · exact sup_le_sup le_rfl (sitesJoin_mono W (Finset.coe_subset.mpr Finset.subset_union_left))
    · exact sup_le_sup le_rfl (sitesJoin_mono W (Finset.coe_subset.mpr Finset.subset_union_right))
  have hl := laws.exhaustion A _ hne hdir (by rw [he]; exact condition_disjoint W C laws N hn hd)
  rw [he] at hl
  constructor
  · rintro _ ⟨F,hf,hU,rfl⟩
    rw [site_information_formula W C laws N hn hs A F hf]
    exact sub_le_sub le_rfl (hl.1 ⟨_,⟨⟨F,hU⟩,rfl⟩,rfl⟩)
  · intro b hb
    apply sub_le_comm.mp
    apply hl.2
    rintro _ ⟨_,⟨F,rfl⟩,rfl⟩
    have hf : Disjoint A F.val := Finset.disjoint_coe.mp (hd.mono_right F.property)
    apply sub_le_comm.mp
    exact hb ⟨F.val,hf,F.property,site_information_formula W C laws N hn hs A _ hf⟩

end
end Entropy
