import Entropy.Matrix.FirstFactor
import Entropy.Matrix.CouplingDefect
namespace Entropy
open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (v : H) (X : G → VonNeumannAlgebra H) (Y N : VonNeumannAlgebra H)

/-- A mirror for each permutation exchanging the root with a site propagates
the root orbit condition to the entire coupling. -/
theorem root_cyclicity (e : G)
    (hd : DenseRange (fun a : (Y ⊔ sitesJoin X Set.univ).toStarSubalgebra => a.val v))
    (hy : Y ≤ N) (hx : X e ≤ N.commutant)
    (hr : ∀ a ∈ X e, a v ∈ vectorOrbit N v)
    (hs : ∀ g, ∃ u ∈ N.commutant, u v ∈ vectorOrbit N v ∧ star u v ∈ vectorOrbit N v ∧
      ∀ b ∈ X g, ∃ a ∈ X e, b = u * a * star u) :
    DenseRange (fun a : N.toStarSubalgebra => a.val v) := by
  classical
  let E := fun _ : Finset G => vectorOrbit N v
  have ht (g) (b) (hb : b ∈ X g) (K : Finset G) (_ : g ∈ K) :
      Set.MapsTo b (E K : Set H) (E K : Set H) := by
    obtain ⟨u,hu,h₁,h₂,hg⟩ := hs g
    obtain ⟨a,ha,rfl⟩ := hg b hb
    intro w hw
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    exact mirror_preserves_orbit N v u hu h₁
      (mirror_preserves_orbit N v a (hx ha) (hr a ha)
        (mirror_preserves_orbit N v (star u) (N.commutant.toStarSubalgebra.star_mem' hu) h₂ hw))
  intro w
  have h := cyclic_subspaces v X Y hd E (fun _ _ _ => le_rfl) (fun _ => orbit_self v N)
    (fun _ ha _ => orbit_invariant v (hy ha)) ht w
  have he : (vectorOrbit N v).starProjection w = w :=
    tendsto_nhds_unique tendsto_const_nhds h
  exact (Submodule.starProjection_eq_self_iff.mp he : w ∈ vectorOrbit N v)

theorem root_defect_cyclicity [Nontrivial H] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (e : G) (A : VonNeumannAlgebra H) (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hf : representsFactor A f) (hv : ‖v‖ = 1)
    (hd : DenseRange (fun a : (Y ⊔ sitesJoin X Set.univ).toStarSubalgebra => a.val v))
    (hy : Y ≤ N) (he : X e ≤ A) (ha : A ≤ N.commutant)
    (hdiag : ∀ i j, i ≠ j → ⟪v,siteUnit f i j v⟫_ℂ = 0)
    (hp : ∀ i, ⟪v,siteUnit f i i v⟫_ℂ ≠ 0)
    (hz : factorEntropy v A N + vonEntropy (vectorDensity f v hv) = 0)
    (hs : ∀ g, ∃ u ∈ N.commutant, u v ∈ vectorOrbit N v ∧ star u v ∈ vectorOrbit N v ∧
      ∀ b ∈ X g, ∃ a ∈ X e, b = u * a * star u) :
    DenseRange (fun a : N.toStarSubalgebra => a.val v) :=
  root_cyclicity v X Y N e hd hy (he.trans ha)
    (fun a h => defect_orbit v hv f hf ha hdiag hp hz a (he h)) hs
end
end Entropy
