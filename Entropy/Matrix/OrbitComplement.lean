import Entropy.Matrix.OrbitLeft
import Entropy.Matrix.OrbitUpper
import Entropy.Matrix.CentralCopy

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I] {M : AlgebraData}
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)

theorem left_abelian : leftOrbit ρ α P ≤ (leftOrbit ρ α P).commutant := by
  unfold leftOrbit
  apply sSup_le
  rintro _ ⟨A,rfl⟩
  apply vn_commute_flip
  apply sSup_le
  rintro _ ⟨B,rfl⟩
  have ha := left_refines ρ α P (show A ≤ A ⊔ B from le_sup_left)
  have hb := left_refines ρ α P (show B ≤ A ⊔ B from le_sup_right)
  exact le_trans hb (le_trans (partition_commutes _) (vn_commute_mono ha))

variable {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)
  (hr : ∀ a, ρ a ∈ stateCentralizer N m.ξ)
  (hi : Function.Injective ρ)
  (ho : ∀ x ∈ stateCentralizer N m.ξ, ∃ a, ρ a = x)
  (hg : generatesMASA α (fun a => vecForm m.ξ (ρ a)) P)
  (hd : DenseRange (fun a : N.toStarSubalgebra => a.val m.ξ))
  (ht : ∀ a ∈ N, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen N m.ξ t x →
      vecForm m.ξ (a*x) = vecForm m.ξ (x*a)) → a ∈ stateCentralizer N m.ξ)
  (hs : ∀ x ∈ N.commutant, mirror m x ∈ N)

include ha hr hi ho hg hd ht hs in
theorem orbit_complement (Q : ∀ A : Finset (FreeGroup ι),
      LabelPartition (Config A I) (operatorData H))
    (he : ∀ A i, projectionAtom (Q A) i = mirror m (ρ (orbitWord α P A i))) :
    let D := sSup (Set.range (fun A => partitionAlgebra (Q A)))
    D = (D ⊔ N).commutant := by
  intro D
  have hc := left_central ρ α P N m.ξ hr
  have hmax := left_maximal ρ α P N m.ξ hr (opposite_cyclic m ha hd) hi ho hg
  have h := ambient_masa N m.ξ (leftBlock ρ α P) (leftOrbit ρ α P)
    (left_refines ρ α P) rfl hc hmax ht
  exact mirror_masa m ha (leftBlock ρ α P) Q (leftOrbit ρ α P) D rfl rfl
    (fun A i => (he A i).symm)
    (fun x hx => ((stateCentralizer_iff N m.ξ x).mp (hc hx)).1) (left_abelian ρ α P) h hs

end
end Entropy
