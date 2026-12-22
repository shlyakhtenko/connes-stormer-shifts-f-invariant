import Entropy.Matrix.SpatialSum
import Entropy.Matrix.PartitionExchange
import Entropy.Matrix.ExchangeErrors

namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
set_option maxHeartbeats 700000
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] [DecidableEq K]
  (W : K → VonNeumannAlgebra H) (N : VonNeumannAlgebra H)

omit [DecidableEq K] [DecidableEq G] in
theorem embedded_exhaustion (j : G ↪ K) :
    sSup (Set.range (fun B : Finset G => N ⊔ sitesJoin W (B.map j))) =
      N ⊔ sitesJoin W (Set.range j) := by
  let M := fun B : Finset G => N ⊔ sitesJoin W (B.map j)
  have h (B) : M B ≤ sSup (Set.range M) := le_sSup (Set.mem_range_self B)
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨B,rfl⟩
    apply sup_le_sup le_rfl
    apply sitesJoin_mono
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact Set.mem_range_self a
  refine sup_le (le_sup_left.trans (h ∅)) ((sitesJoin_le W).mpr ?_)
  rintro _ ⟨a,rfl⟩
  exact ((sitesJoin_le W).mp (le_refl (sitesJoin W (({a} : Finset G).map j)))
    _ (Finset.mem_map.mpr ⟨a,by simp,rfl⟩)).trans (le_sup_right.trans (h {a}))

variable [Nontrivial H] (v : H) (hv : ‖v‖ = 1)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
  (hn : N ≤ (sitesJoin W Set.univ).commutant) (hs : siteScope W N)

omit [DecidableEq G] in
include hv hw hc hn hs in
theorem site_difference_limit (j : G ↪ K) (A : Finset K)
    (hd : Disjoint (A : Set K) (Set.range j)) :
    Tendsto (fun B : Finset G => siteConditional v W (A ∪ B.map j) N -
      siteConditional v W (B.map j) N) atTop
      (𝓝 (siteConditional v W A (N ⊔ sitesJoin W (Set.range j)))) := by
  let M := fun B : Finset G => N ⊔ sitesJoin W (B.map j)
  have hm : Monotone M := fun _ _ h =>
    sup_le_sup le_rfl (sitesJoin_mono W (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h)))
  have hl := variational_site_laws v hv W hw hc
  have ha := condition_disjoint W _ hl N hn hd
  have ht := partition_conditioning v hv _ (finite_sites_factor W hw hc A) M hm _
    (embedded_exhaustion W N j) (vn_commute_flip ha)
  refine ht.congr (fun B => ?_)
  have hb : Disjoint A (B.map j) := Finset.disjoint_coe.mp (hd.mono_right (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact Set.mem_range_self a))
  rw [hl.chain _ _ N hs hb (condition_sites W N hn _),add_sub_cancel_left]
  rfl

end
end Entropy
