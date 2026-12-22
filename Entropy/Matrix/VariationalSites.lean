import Entropy.Matrix.SiteScope
import Entropy.Matrix.PartitionLimit
import Entropy.Matrix.ComplementaryJoins
import Entropy.Matrix.SiteLimit

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) (hv : ‖v‖ = 1) (W : G → VonNeumannAlgebra H)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)

include hv hw hc in
theorem variational_site_laws [DecidableEq G] :
    SiteEntropyLaws W (siteConditional v W) (siteScope W) where
  commute := hc
  empty N := by
    rw [siteConditional,Finset.coe_empty,sitesJoin_empty]
    exact factor_empty v hv N
  chain A B N hs hd hn := by
    have h := sitesJoin_commute W hc (Finset.disjoint_coe.mpr hd)
    have ha := finite_sites_factor W hw hc A
    have hb := finite_sites_factor W hw hc B
    have he : sitesJoin W (↑(A ∪ B : Finset G)) = sitesJoin W A ⊔ sitesJoin W B := by
      rw [Finset.coe_union,sitesJoin_union]
    rw [he] at hn
    unfold siteConditional
    rw [he,sup_comm N]
    rcases hs with hp | ⟨P,hp,hu,rfl⟩
    · exact factor_chain v hv ha hb h hp (vn_commute_flip hn)
    · have hh := sites_complement_limit W hw hc P hp hu (A ∪ B)
      rw [he] at hh
      exact complementary_chain v hv ha hb h hh (vn_commute_flip hn)
  antitone A N L hn hl := by
    obtain ⟨I,fi,di,ni,f,hf⟩ := finite_sites_factor W hw hc A
    unfold siteConditional
    rw [factor_entropy_eq f hf v hv (vn_commute_flip hl),
      factor_entropy_eq f hf v hv (vn_commute_flip (hn.trans hl))]
    exact trace_conditional_anti f v hv _ hn
  exhaustion A D hn hd he := by
    obtain ⟨I,fi,di,ni,f,hf⟩ := finite_sites_factor W hw hc A
    have hh : Set.EqOn (siteConditional v W A) (traceConditional f v (sitesJoin W A)) D :=
      fun _ hx => factor_entropy_eq f hf v hv (vn_commute_flip ((le_sSup hx).trans he))
    rw [Set.image_congr hh,siteConditional,factor_entropy_eq f hf v hv (vn_commute_flip he)]
    exact directed_conditional f v D hn hd hv _
  dual A N hn := by
    rw [sup_comm N]
    exact factor_dual v hv (finite_sites_factor W hw hc A) (vn_commute_flip hn)

end
end Entropy
