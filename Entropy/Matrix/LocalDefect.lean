import Entropy.Matrix.RegionCyclicity
import Entropy.Matrix.ShiftCyclicity
namespace Entropy
open VonNeumannAlgebra Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {G H I : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [Fintype I] [DecidableEq I] [Nonempty I]
  (v : H) (hv : ‖v‖ = 1) (X Y : G → VonNeumannAlgebra H)
  (f : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hx : ∀ A : Finset G, sitesJoin X A = representedBlock (f A))
  (w : I → ℝ) (hm : ∀ A, vonEntropy (vectorDensity (f A) v hv) = size A * spectralSum w)

include hx hm in
theorem local_defect_bound (hw : ∀ i, 0 < w i) (ht : ∑ i, w i = 1)
    (he : ∀ A, size A * spectralSum w +
      factorEntropy v (representedBlock (f A)) (sitesJoin Y Set.univ) = eigenEntropy w A) :
    localDefectBound v X Y (spectralSum w) (Fintype.card I) := by
  intro A N hy hn
  have ha := (sitesJoin_mono X (Set.subset_univ (A : Set G))).trans hn
  rw [hx] at ha ⊢
  have h := coupling_defect v hv (f A) (represented_block _) w (fun i => (hw i).le)
    ht A ha hy (hm A) (he A)
  rw [add_comm (factorEntropy _ _ _),size,add_comm (1 : ℝ)]
  exact ⟨h.1,h.2.2.1⟩

include hx hm in
theorem local_root_orbit [One G]
    (hd : ∀ A i j, i ≠ j → ⟪v,siteUnit (f A) i j v⟫_ℂ = 0)
    (hp : ∀ A i, ⟪v,siteUnit (f A) i i v⟫_ℂ ≠ 0)
    (A : Finset G) (N : VonNeumannAlgebra H) (ha : 1 ∈ A)
    (hn : sitesJoin X Set.univ ≤ N.commutant)
    (hz : factorEntropy v (sitesJoin X A) N + size A * spectralSum w = 0) :
    ∀ a ∈ X 1, a v ∈ vectorOrbit N v := by
  have h := (sitesJoin_mono X (Set.subset_univ (A : Set G))).trans hn
  have he : X 1 ≤ sitesJoin X A := (sitesJoin_le X).mp le_rfl 1 ha
  rw [hx] at h he hz
  rw [← hm] at hz
  exact fun a h' => defect_orbit v hv (f A) (represented_block _) h (hd A) (hp A) hz a (he h')

variable [Group G] {T : AlgebraData} (S : TensorSystem G T)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

omit [Nontrivial H] [Nonempty I] [DecidableEq G] in
theorem site_matrix_chart (g : G) :
    representsFactor (leftSites S π g)
      ((π.comp (S.site g)).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b)) := by
  let F := π.comp (S.site g)
  intro x
  rw [leftSites,finite_representation_closed]
  exact ⟨fun ⟨a,h⟩ => ⟨b.symm a,by change F (b (b.symm a)) = x; rwa [b.apply_symm_apply]⟩,
    fun ⟨a,h⟩ => ⟨b a,h⟩⟩
end
end Entropy
