import Entropy.Matrix.SpatialExchange

namespace Entropy
open VonNeumannAlgebra Function
noncomputable section
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem sites_image (W : K → VonNeumannAlgebra H) (i : G → K) (A : Set G) :
    sitesJoin W (i '' A) = sitesJoin (fun g => W (i g)) A := by
  apply le_antisymm
  · apply (sitesJoin_le W).mpr
    rintro _ ⟨g,hg,rfl⟩
    exact (sitesJoin_le (fun g => W (i g))).mp le_rfl g hg
  exact (sitesJoin_le _).mpr fun g hg =>
    (sitesJoin_le W).mp le_rfl _ ⟨g,hg,rfl⟩

theorem sites_map (W : K → VonNeumannAlgebra H) (i : G ↪ K) (A : Finset G) :
    sitesJoin W (A.map i) = sitesJoin (fun g => W (i g)) A := by
  exact (congrArg (sitesJoin W) (show (↑(A.map i) : Set K) = i '' (A : Set G) from
    Set.ext fun _ => Finset.mem_map)).trans (sites_image W i A)

variable (X Y : G → VonNeumannAlgebra H)
def splitSites : G ⊕ G → VonNeumannAlgebra H := Sum.elim X Y

theorem split_full :
    sitesJoin (splitSites X Y) Set.univ = sitesJoin X Set.univ ⊔ sitesJoin Y Set.univ := by
  have h : (Set.univ : Set (G ⊕ G)) = Sum.inl '' (Set.univ : Set G) ∪ Sum.inr '' (Set.univ : Set G) := by
    ext x
    cases x <;> simp
  rw [h,sitesJoin_union,sites_image,sites_image]
  rfl

theorem diagonal_sites (A : Set G) :
    sitesJoin (fun g => X g ⊔ Y g) A = sitesJoin X A ⊔ sitesJoin Y A := by
  apply le_antisymm
  · exact (sitesJoin_le _).mpr fun g hg =>
      sup_le_sup ((sitesJoin_le X).mp le_rfl g hg) ((sitesJoin_le Y).mp le_rfl g hg)
  have h := (sitesJoin_le (fun g => X g ⊔ Y g)).mp (le_refl (sitesJoin (fun g => X g ⊔ Y g) A))
  exact sup_le ((sitesJoin_le X).mpr (fun i hi => le_sup_left.trans (h i hi)))
    ((sitesJoin_le Y).mpr (fun i hi => le_sup_right.trans (h i hi)))

end
end Entropy
