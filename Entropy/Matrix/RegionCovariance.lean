import Entropy.Matrix.EnlargementEntropy
import Entropy.Matrix.SpatialEntropy
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (v : H) (hv : ‖v‖ = 1) (X Y : G → VonNeumannAlgebra H)
  (U : G → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
  (hx : ∀ g i, carriesVN (U g).conjStarAlgEquiv (X i) (X (g * i)))
  (hy : ∀ g i, carriesVN (U g).conjStarAlgEquiv (Y i) (Y (g * i)))
  (f : ℕ → G) (n : ℕ)

def regionQ (i : RankTwo → G) :=
  (sitesJoin X Set.univ ⊔ sitesJoin Y (enlargement f i n)).commutant

def regionP (i : RankTwo → G) :=
  (regionQ X Y f n i ⊔ (sitesJoin X (enlargement f i n) ⊔ sitesJoin Y (enlargement f i n))).commutant

omit [DecidableEq G] in
theorem translate_enlargement (i : RankTwo → G) (s : RankTwo) :
    (Equiv.mulLeft (i s)⁻¹) '' enlargement f i n = enlargement f (rerootMap s i) n := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (reroot_enlargement f i s n x).mpr hx
  intro h
  exact ⟨i s * y,(reroot_enlargement f i s n _).mp (by simpa using h),inv_mul_cancel_left _ _⟩

include hx hy in
omit [DecidableEq G] [Nontrivial H] in
theorem region_covariance (i : RankTwo → G) (s : RankTwo) :
    let e := (U (i s)⁻¹).conjStarAlgEquiv
    carriesVN e (regionP X Y f n i) (regionP X Y f n (rerootMap s i)) ∧
    carriesVN e (regionQ X Y f n i) (regionQ X Y f n (rerootMap s i)) := by
  let σ := Equiv.mulLeft (i s)⁻¹
  have ha := carries_sites X σ (hx _) (translate_enlargement f n i s)
  have hb := carries_sites Y σ (hy _) (translate_enlargement f n i s)
  have hc := carries_sites X σ (hx _) (show σ '' Set.univ = Set.univ from
    Set.image_univ.trans σ.surjective.range_eq)
  have hq := (hc.join hb).commutant
  exact ⟨(hq.join (ha.join hb)).commutant,hq⟩

include hx in
omit [Nontrivial H] in
theorem translated_block_sites (i : RankTwo → G) (s : RankTwo) (A : Finset RankTwo) :
    carriesVN (U (i s)⁻¹).conjStarAlgEquiv
      (sitesJoin X ((leftSet s A).biUnion (imageBlock f n i)))
      (sitesJoin X (A.biUnion (imageBlock f n (rerootMap s i)))) := by
  rw [block_union_reroot,Finset.coe_map]
  exact carries_sites X (Equiv.mulLeft (i s)⁻¹) (hx _) rfl
def regionValue (N : (RankTwo → G) → VonNeumannAlgebra H) (A : Finset RankTwo) (i : RankTwo → G) :=
  let Z := A.biUnion (imageBlock f n i)
  factorEntropy v (sitesJoin X Z ⊔ sitesJoin Y Z) (N i)

include hu hv hx hy in
theorem region_value_reroot
    (mx : ∀ i, matrixFactor (X i)) (my : ∀ i, matrixFactor (Y i))
    (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
    (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
    (cc : ∀ i k, X i ≤ (Y k).commutant)
    (N : (RankTwo → G) → VonNeumannAlgebra H)
    (hn : ∀ i, N i ≤ (sitesJoin X (enlargement f i n) ⊔ sitesJoin Y (enlargement f i n)).commutant)
    (hc : ∀ i s, carriesVN (U (i s)⁻¹).conjStarAlgEquiv (N i) (N (rerootMap s i)))
    (i : RankTwo → G) (s : RankTwo) (A : Finset RankTwo) :
    regionValue v X Y f n N A (rerootMap s i) = regionValue v X Y f n N (leftSet s A) i := by
  let Z := (leftSet s A).biUnion (imageBlock f n i)
  have hz : (↑Z : Set G) ⊆ enlargement f i n := by
    rw [← image_blocks_cover f n i]
    intro x h
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp h
    exact Set.mem_iUnion.mpr ⟨t,ht⟩
  have hxy : sitesJoin X Z ≤ (sitesJoin Y Z).commutant := by
    apply (sitesJoin_le X).mpr
    intro j _
    exact vn_commute_flip ((sitesJoin_le Y).mpr fun k _ => vn_commute_flip (cc j k))
  have hm := join_matrix_factor (finite_sites_factor X mx cx Z) (finite_sites_factor Y my cy Z) hxy
  have hd := vn_commute_flip ((hn i).trans (vn_commute_mono
    (sup_le_sup (sitesJoin_mono X hz) (sitesJoin_mono Y hz))))
  have he := spatial_entropy (U (i s)⁻¹) v hv hm hd
    ((translated_block_sites X U hx f n i s A).join (translated_block_sites Y U hy f n i s A))
    (hc i s)
  rw [hu] at he
  exact he

end
end Entropy
