import Entropy.Matrix.RandomEntropyTests
import Entropy.Matrix.BlockExpectation
namespace Entropy
open VonNeumannAlgebra MeasureTheory Function
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [Countable G] [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  (v : H) (hv : ‖v‖ = 1) (X Y : G → VonNeumannAlgebra H)
  (mx : ∀ i, matrixFactor (X i)) (my : ∀ i, matrixFactor (Y i))
  (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
  (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
  (cc : ∀ i k, X i ≤ (Y k).commutant)


include hv mx my cx cy cc in
theorem enlargement_entropy (f : ℕ → G) (n : ℕ) (A : Finset RankTwo) :
    let U := fun i => enlargement f i n
    let Z := fun i => A.biUnion (imageBlock f n i)
    let Q := fun i => (sitesJoin X Set.univ ⊔ sitesJoin Y (U i)).commutant
    let B := fun i => sitesJoin X (U i) ⊔ sitesJoin Y (U i)
    let P := fun i => (Q i ⊔ B i).commutant
    let J := fun i => sitesJoin X (Z i) ⊔ sitesJoin Y (Z i)
    (∀ i, Q i = (P i ⊔ B i).commutant) ∧
    Measurable (fun i => factorEntropy v (J i) (P i)) ∧
    Measurable (fun i => factorEntropy v (J i) (Q i)) ∧
    Measurable (fun i => siteConditional v X (Z i) (Q i ⊔ sitesJoin Y (U i))) ∧
    Measurable (fun i => siteConditional v Y (Z i) (P i ⊔ sitesJoin X (U i))) := by
  intro U Z Q B P J
  have hu (x : G) : Measurable (fun i => x ∈ U i) :=
    (measurable_set_mem x).comp (measurable_enlargement f n)
  have hz (x : G) : Measurable (fun i => x ∈ Z i) := by
    simp only [Z,Finset.mem_biUnion]
    exact Measurable.exists fun s => measurable_const.and (image_block_measurable f n s x)
  have hs (i) : ↑(Z i) ⊆ U i := by
    intro x hx
    obtain ⟨s,_,h⟩ := Finset.mem_biUnion.mp hx
    rw [show U i = ⋃ t, (imageBlock f n i t : Set G) from (image_blocks_cover f n i).symm]
    exact Set.mem_iUnion.mpr ⟨s,h⟩
  obtain ⟨he,hq,hp⟩ := random_split_sides v hv X Y mx my cx cy cc U hu
  have a := random_entropy_tests v X Y U hu P hp Z hz hs
  have b := random_entropy_tests v X Y U hu Q hq Z hz hs
  exact ⟨he,a.1,b.1,b.2.1,a.2.2⟩
end
end Entropy
