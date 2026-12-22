import Entropy.Matrix.RegionDefects
import Entropy.Matrix.RegionInclusions
import Entropy.Matrix.RootFlip
open scoped InnerProductSpace
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (v : H) (X Y : G → VonNeumannAlgebra H) (f : ℕ → G) (n : ℕ)

variable [Nontrivial H] (hv : ‖v‖ = 1)
  (cx : ∀ j k, j ≠ k → X j ≤ (X k).commutant)
  (cy : ∀ j k, j ≠ k → Y j ≤ (Y k).commutant)
  (cc : ∀ j k, X j ≤ (Y k).commutant)
  (s t : ℝ) (hs : ∀ A, siteConditional v X A ⊥ = size A * s)
  (ht : ∀ A, siteConditional v Y A ⊥ = size A * t)

variable [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableMul₂ G] [MeasurableInv G] (r : GaboriauLyonsInput G)
  (hf : f 0 = 1) (hp : 0 < n)
  (U : G → H ≃ₗᵢ[ℂ] H) (hu : ∀ g, U g v = v)
  (hx : ∀ g i, carriesVN (U g).conjStarAlgEquiv (X i) (X (g * i)))
  (hy : ∀ g i, carriesVN (U g).conjStarAlgEquiv (Y i) (Y (g * i)))

def regionCondition (i : RankTwo → G) :=
  regionQ X Y f n i ⊔ sitesJoin Y (enlargement f i n)

def localDefectBound (C : ℝ) : Prop :=
  ∀ (A : Finset G) (N : VonNeumannAlgebra H), sitesJoin Y Set.univ ≤ N →
    sitesJoin X Set.univ ≤ N.commutant →
    0 ≤ factorEntropy v (sitesJoin X A) N + size A * s ∧
    factorEntropy v (sitesJoin X A) N + size A * s ≤ C * Real.log (1 + size A)

include hv cx cy cc hs ht hf hp hu hx hy in
theorem region_cyclicity (d b : ℕ) (mx : ∀ j, matrixSizeLE d (X j))
    (my : ∀ j, matrixSizeLE b (Y j)) (C E : ℝ) (hc : 0 ≤ C + E)
    (hl : localDefectBound v X Y s C) (hr : localDefectBound v Y X t E)
    (hjoint : DenseRange (fun a : (sitesJoin Y Set.univ ⊔ sitesJoin X Set.univ).toStarSubalgebra =>
      a.val v))
    (hroot : ∀ (A : Finset G) (N : VonNeumannAlgebra H), 1 ∈ A → sitesJoin Y Set.univ ≤ N →
      sitesJoin X Set.univ ≤ N.commutant → factorEntropy v (sitesJoin X A) N + size A * s = 0 →
      ∀ a ∈ X 1, a v ∈ vectorOrbit N v)
    {I : Type} [Fintype I] [DecidableEq I]
    (j : G → Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hj : ∀ g, representsFactor (X g) (j g))
    (hflip : ∀ g, 1 ≠ g → ∃ y ∈ sitesJoin Y Set.univ, blockFlip (j 1) (j g) v = y v) :
    ∀ᵐ i ∂r.law, DenseRange (fun a : (regionCondition X Y f n i).toStarSubalgebra => a.val v) := by
  have hinc := fun i => region_inclusions X Y cx cy cc (enlargement f i n)
  have hz := region_defects_vanish v X Y f n hv cx cy cc s t hs ht r hf hp U hu hx hy d b mx my
    (C + E) hc (by
      intro A
      filter_upwards with i
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hinc i
      let Z := A.biUnion (imageBlock f n i)
      have a := hl Z _ h₁ h₂
      have c := hr Z _ h₃ h₄
      rw [add_mul]
      exact ⟨a.1,c.1,add_le_add a.2 c.2⟩)
  filter_upwards [hz,r.rooted] with i hi hi'
  obtain ⟨hy',hx',_⟩ := hinc i
  have hm := (image_block_size f n i 1 hp hf).1
  rw [hi'] at hm
  have he : factorEntropy v (sitesJoin X (imageBlock f n i 1)) (regionCondition X Y f n i) +
      size (imageBlock f n i 1) * s = 0 := by
    simpa only [regionError,sideBlock,siteConditional,singleton_biUnion] using (hi {1}).1
  exact root_cyclicity v X _ _ 1 hjoint hy'
    (((sitesJoin_le X).mp le_rfl 1 (Set.mem_univ _)).trans hx')
    (hroot _ _ hm hy' hx' he)
    (root_flip_orbit v X _ _ 1 j hj hy' hx' cx hflip)
end
end Entropy
