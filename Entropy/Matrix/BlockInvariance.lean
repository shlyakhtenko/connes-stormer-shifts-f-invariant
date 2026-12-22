import Entropy.Matrix.BlockPair
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (v : H) (hv : ‖v‖ = 1) (X Y : G → VonNeumannAlgebra H)
  (U : G → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
  (hx : ∀ g i, carriesVN (U g).conjStarAlgEquiv (X i) (X (g * i)))
  (hy : ∀ g i, carriesVN (U g).conjStarAlgEquiv (Y i) (Y (g * i)))
  (f : ℕ → G) (n : ℕ)
  (r : GaboriauLyonsInput G)
    (mx : ∀ i, matrixFactor (X i)) (my : ∀ i, matrixFactor (Y i))
    (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
    (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
    (cc : ∀ i k, X i ≤ (Y k).commutant)

include hu hv hx hy mx my cx cy cc in
theorem mean_block_invariance
    (N : (RankTwo → G) → VonNeumannAlgebra H)
    (hn : ∀ i, N i ≤ (sitesJoin X (enlargement f i n) ⊔ sitesJoin Y (enlargement f i n)).commutant)
    (hc : ∀ i s, carriesVN (U (i s)⁻¹).conjStarAlgEquiv (N i) (N (rerootMap s i)))
    (hm : ∀ F, Measurable (fun i => blockPair v X Y f n N i F))
    (s : RankTwo) (F : Finset (RankTwo ⊕ RankTwo)) :
    let L := meanSite r.law (blockPair v X Y f n N)
    L (F.map (simultaneous s).toEmbedding) = L F := by
  have he := integral_map (reroot_measurable (G := G) s).aemeasurable
    ((hm F).aestronglyMeasurable (μ := r.law.map (rerootMap s)))
  rw [r.invariant s] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro i
  obtain ⟨A,B,rfl⟩ : ∃ A B : Finset RankTwo, F = A.disjSum B :=
    ⟨_,_,F.toLeft_disjSum_toRight.symm⟩
  have e : (leftSet s A).disjSum (leftSet s B) =
      (A.disjSum B).map (simultaneous s).toEmbedding := by
    ext x; cases x <;> simp [leftSet,simultaneous,mem_map_equiv]
  simp only [← e,block_pair_eval]
  let Z := fun C => (leftSet s C).biUnion (imageBlock f n i)
  have hf := join_matrix_factor (finite_sites_factor X mx cx (Z A))
    (finite_sites_factor Y my cy (Z B)) (mixed_sites_commute X Y cc _ _)
  have hd := vn_commute_flip ((hn i).trans (vn_commute_mono
    (sup_le_sup (sitesJoin_mono X (block_union_subset f n i (leftSet s A)))
      (sitesJoin_mono Y (block_union_subset f n i (leftSet s B))))))
  have h := spatial_entropy (U (i s)⁻¹) v hv hf hd
    ((translated_block_sites X U hx f n i s A).join (translated_block_sites Y U hy f n i s B))
    (hc i s)
  rw [hu] at h
  exact h.symm
end
end Entropy
