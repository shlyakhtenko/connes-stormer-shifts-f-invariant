import Entropy.Matrix.GeneralChain
import Entropy.Matrix.VariationalTree
import Entropy.Matrix.ArakiConditional

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) (hv : ‖v‖ = 1) (W : G → VonNeumannAlgebra H)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)

include hv hw hc in
theorem general_site_laws [DecidableEq G] :
    SiteEntropyLaws W (siteConditional v W) := by
  have old := variational_site_laws v hv W hw hc
  refine ⟨hc,old.empty,?_,old.antitone,old.exhaustion,old.dual⟩
  intro A B N _ hd hn
  have he : sitesJoin W (↑(A ∪ B : Finset G)) = sitesJoin W A ⊔ sitesJoin W B := by
    rw [Finset.coe_union,sitesJoin_union]
  rw [he] at hn
  unfold siteConditional
  rw [he,sup_comm N]
  exact factor_chain_general v (finite_sites_factor W hw hc A) (finite_sites_factor W hw hc B)
    (sitesJoin_commute W hc (Finset.disjoint_coe.mpr hd)) (vn_commute_flip hn) hv

include hv hw hc in
theorem general_site_information [DecidableEq G] (N : VonNeumannAlgebra H)
    (hn : N ≤ (sitesJoin W Set.univ).commutant) (A : Finset G) (U : Set G)
    (hd : Disjoint (↑A : Set G) U) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : representsFactor (sitesJoin W A) f) :
    let h := fun F => siteConditional v W F N
    h ∅ = 0 ∧ Submodular h ∧
    (∀ V : Finset G, Disjoint A V →
      siteInfo h A V = h A - siteConditional v W A (N ⊔ sitesJoin W V)) ∧
    (∀ V B : Finset G, V ⊆ B → Disjoint A B →
      0 ≤ siteInfo h A V ∧ siteInfo h A V ≤ siteInfo h A B) ∧
    IsLUB (infoSet h A U) (h A - siteConditional v W A (N ⊔ sitesJoin W U)) ∧
    h A - siteConditional v W A (N ⊔ sitesJoin W U) ≤ 2 * vonEntropy (vectorDensity f v hv) := by
  have laws := general_site_laws v hv W hw hc
  have hs := conditioned_submodular W _ laws N hn trivial
  refine ⟨laws.empty N,hs,site_information_formula W _ laws N hn trivial A,?_,
    conditioned_exhaustion W _ laws N hn trivial A U hd,?_⟩
  · intro V B hV hB
    refine ⟨?_,info_monotone _ hs A hV hB⟩
    simpa [siteInfo,laws.empty] using info_monotone _ hs A (Finset.empty_subset V) (hB.mono_right hV)
  · have ha := (araki_duality f hf v hv (vn_commute_flip (condition_sites W N hn A))).2.2.2.1
    have hb := (araki_duality f hf v hv (vn_commute_flip (condition_disjoint W _ laws N hn hd))).2.2.1
    change factorEntropy v (sitesJoin W A) N - factorEntropy v (sitesJoin W A)
      (N ⊔ sitesJoin W U) ≤ _
    linarith
end
end Entropy
