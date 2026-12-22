import Entropy.Matrix.RootCyclicity
import Entropy.Matrix.MatrixSwaps

namespace Entropy
open Matrix VonNeumannAlgebra
noncomputable section
variable {G H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (v : H) (X : G → VonNeumannAlgebra H)
  (Y N : VonNeumannAlgebra H) (e : G)
  (f : G → Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hf : ∀ g, representsFactor (X g) (f g))

include hf in
theorem root_flip_orbit (hy : Y ≤ N) (hx : sitesJoin X Set.univ ≤ N.commutant)
    (hc : ∀ i j, i ≠ j → X i ≤ (X j).commutant)
    (hm : ∀ g, e ≠ g → ∃ y ∈ Y, blockFlip (f e) (f g) v = y v) :
    ∀ g, ∃ u ∈ N.commutant, u v ∈ vectorOrbit N v ∧ star u v ∈ vectorOrbit N v ∧
      ∀ b ∈ X g, ∃ a ∈ X e, b = u * a * star u := by
  intro g
  by_cases h : e = g
  · subst g
    refine ⟨1,N.commutant.one_mem,orbit_self v N,by rw [star_one]; exact orbit_self v N,?_⟩
    exact fun b hb => ⟨b,hb,by simp⟩
  have hcomm (i j k l) : Commute (siteUnit (f e) i j) (siteUnit (f g) k l) :=
    mem_commutant_iff.mp (hc g e (Ne.symm h) ((hf g _).mpr ⟨_,rfl⟩)) _ ((hf e _).mpr ⟨_,rfl⟩)
  have hu : blockFlip (f e) (f g) ∈ N.commutant := by
    apply hx
    apply (sitesJoin X Set.univ).toStarSubalgebra.sum_mem
    intro i _
    apply (sitesJoin X Set.univ).toStarSubalgebra.sum_mem
    intro j _
    exact (sitesJoin X Set.univ).mul_mem
      ((sitesJoin_le X).mp le_rfl e (Set.mem_univ _) ((hf e _).mpr ⟨_,rfl⟩))
      ((sitesJoin_le X).mp le_rfl g (Set.mem_univ _) ((hf g _).mpr ⟨_,rfl⟩))
  obtain ⟨y,hy',he⟩ := hm g h
  have h₁ : blockFlip (f e) (f g) v ∈ vectorOrbit N v := by
    rw [he]
    exact orbit_invariant v (hy hy') (orbit_self v N)
  refine ⟨_,hu,h₁,by rw [blockFlip_star _ _ hcomm]; exact h₁,?_⟩
  intro b hb
  obtain ⟨a,rfl⟩ := (hf g b).mp hb
  refine ⟨f e a,(hf e _).mpr ⟨a,rfl⟩,?_⟩
  simpa only [blockFlip_star _ _ hcomm] using (flip_conjugation _ _ hcomm a).symm
end
end Entropy
