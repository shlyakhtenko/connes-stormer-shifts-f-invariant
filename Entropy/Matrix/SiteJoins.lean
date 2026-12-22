import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def vnIntersection (s : Set (VonNeumannAlgebra H)) : VonNeumannAlgebra H where
  toStarSubalgebra := ⨅ N : s, N.val.toStarSubalgebra
  centralizer_centralizer' := by
    refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
    intro x hx
    apply StarSubalgebra.mem_iInf.mpr
    intro N
    change x ∈ N.val
    rw [← SetLike.mem_coe,← N.val.centralizer_centralizer]
    intro y hy
    apply hx y
    intro z hz
    exact hy z (StarSubalgebra.mem_iInf.mp hz N)

scoped instance vnInf : InfSet (VonNeumannAlgebra H) := ⟨vnIntersection⟩

theorem vn_intersection_iff (s : Set (VonNeumannAlgebra H)) (a : H →L[ℂ] H) :
    a ∈ sInf s ↔ ∀ N ∈ s, a ∈ N := by
  change a ∈ (⨅ N : s, N.val.toStarSubalgebra) ↔ _
  rw [StarSubalgebra.mem_iInf]
  exact ⟨fun h N hN => h ⟨N,hN⟩,fun h N => h _ N.property⟩

scoped instance vnLattice : CompleteLattice (VonNeumannAlgebra H) :=
  completeLatticeOfInf _ fun s => by
    constructor
    · intro N hN a ha
      exact (vn_intersection_iff s a).mp ha N hN
    · intro N hN a ha
      exact (vn_intersection_iff s a).mpr fun B hB => hN hB ha

theorem vn_commute_flip {A B : VonNeumannAlgebra H} (h : A ≤ B.commutant) :
    B ≤ A.commutant := by
  intro b hb
  exact mem_commutant_iff.mpr fun a ha => (mem_commutant_iff.mp (h ha) b hb).symm

theorem vn_commute_mono {A B : VonNeumannAlgebra H} (h : A ≤ B) :
    B.commutant ≤ A.commutant :=
  vn_commute_flip (by rwa [commutant_commutant])

variable {G : Type} (W : G → VonNeumannAlgebra H)

def sitesJoin (U : Set G) := ⨆ x ∈ U, W x

theorem sitesJoin_le {U : Set G} {N : VonNeumannAlgebra H} :
    sitesJoin W U ≤ N ↔ ∀ x ∈ U, W x ≤ N := by simp [sitesJoin]

theorem sitesJoin_mono : Monotone (sitesJoin W) := by
  intro U V huv
  exact (sitesJoin_le W).mpr fun x hx => (sitesJoin_le W).mp le_rfl x (huv hx)

theorem sitesJoin_union (U V : Set G) :
    sitesJoin W (U ∪ V) = sitesJoin W U ⊔ sitesJoin W V := by
  apply le_antisymm
  · apply (sitesJoin_le W).mpr
    rintro x (hx|hx)
    · exact ((sitesJoin_le W).mp le_rfl x hx).trans le_sup_left
    · exact ((sitesJoin_le W).mp le_rfl x hx).trans le_sup_right
  · exact sup_le (sitesJoin_mono W Set.subset_union_left) (sitesJoin_mono W Set.subset_union_right)

theorem sitesJoin_commute (hw : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    {U V : Set G} (h : Disjoint U V) :
    sitesJoin W U ≤ (sitesJoin W V).commutant := by
  apply (sitesJoin_le W).mpr
  intro x hx
  apply vn_commute_flip
  apply (sitesJoin_le W).mpr
  intro y hy
  exact hw y x (fun he => Set.disjoint_left.mp h hx (he ▸ hy))

theorem sitesJoin_empty : sitesJoin W ∅ = ⊥ := by simp [sitesJoin]

theorem sitesJoin_directed (N : VonNeumannAlgebra H) (U : Set G) :
    (⨆ F : {F : Finset G // (↑F : Set G) ⊆ U}, N ⊔ sitesJoin W F.val) =
      N ⊔ sitesJoin W U := by
  classical
  apply le_antisymm
  · exact iSup_le fun F => sup_le_sup_left (sitesJoin_mono W F.property) _
  · let B := fun F : {F : Finset G // (↑F : Set G) ⊆ U} => N ⊔ sitesJoin W F.val
    apply sup_le
    · exact le_sup_left.trans (le_iSup B ⟨∅,by simp⟩)
    apply (sitesJoin_le W).mpr
    intro x hx
    let F : {F : Finset G // (↑F : Set G) ⊆ U} := ⟨{x},by simpa using hx⟩
    have he : W x ≤ sitesJoin W F.val := (sitesJoin_le W).mp le_rfl x (by simp [F])
    exact he.trans (le_sup_right.trans (le_iSup B F))

end
end Entropy
