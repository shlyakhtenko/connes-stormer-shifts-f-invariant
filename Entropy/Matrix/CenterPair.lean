import Entropy.Matrix.ConcreteCenter
import Entropy.Matrix.VariationalSites

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem center_pair (Z : VonNeumannAlgebra H) :
    vnCenter Z = (Z.commutant ⊔ Z).commutant ∧
    Z.commutant = (vnCenter Z ⊔ Z).commutant :=
  have hp : vnCenter Z ≤ Z := fun a ha => ((vnCenter_iff Z a).mp ha).1
  have hq : vnCenter Z ≤ Z.commutant := fun a ha => mem_commutant_iff.mpr
    (fun b hb => (((vnCenter_iff Z a).mp ha).2 b hb).symm.eq)
  have hu : (Z.commutant ⊔ Z).commutant ≤ Z :=
    (vn_commute_mono (show Z.commutant ≤ Z.commutant ⊔ Z from le_sup_left)).trans
      (commutant_commutant Z).le
  have hv : (Z.commutant ⊔ Z).commutant ≤ Z.commutant := vn_commute_mono le_sup_right
  ⟨le_antisymm (vn_commute_flip (sup_le (vn_commute_mono hp) (vn_commute_flip hq)))
    (fun a ha => (vnCenter_iff Z a).mpr ⟨hu ha,fun b hb =>
      (mem_commutant_iff.mp (hv ha) b hb).symm⟩),
    congrArg (fun T : VonNeumannAlgebra H => T.commutant) (sup_eq_right.mpr hp).symm⟩

theorem coupling_conditioning {X Y : VonNeumannAlgebra H} (hc : X ≤ Y.commutant) :
    X ≤ ((X ⊔ Y).commutant ⊔ Y).commutant ∧
    Y ≤ (vnCenter (X ⊔ Y) ⊔ X).commutant :=
  have hp : vnCenter (X ⊔ Y) ≤ (X ⊔ Y).commutant :=
    (center_pair (X ⊔ Y)).1.le.trans (vn_commute_mono le_sup_right)
  ⟨vn_commute_flip (sup_le (vn_commute_mono le_sup_left) (vn_commute_flip hc)),
    vn_commute_flip (sup_le (hp.trans (vn_commute_mono le_sup_right)) hc)⟩

open FreeGroup

theorem center_conditional_sum [Nontrivial H] {ι : Type} [DecidableEq ι] [Fintype ι]
    (v : H) (hv : ‖v‖ = 1) (W : FreeGroup ι → VonNeumannAlgebra H)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant) :
    let Z := sitesJoin W Set.univ
    let C := siteConditional v W
    partitionLimit (vnCenter Z) →
    (∀ g A, C (leftSet g A) (vnCenter Z) = C A (vnCenter Z)) →
    (∀ g A, C (leftSet g A) Z.commutant = C A Z.commutant) →
    0 ≤ f (fun A => C A Z.commutant) + f (fun A => C A (vnCenter Z)) :=
  let Z := sitesJoin W Set.univ
  fun hp hi hj =>
    have h := center_pair Z
    have hs : siteScope W Z.commutant :=
      Or.inr ⟨vnCenter Z,hp,h.1.le.trans (vn_commute_mono le_sup_right),h.2⟩
    (scoped_conditioned_tree W _ (variational_site_laws v hv W hw hc)
      Z.commutant (vnCenter Z) h.2 h.1 hs (Or.inl hp) hj hi).2.2.2

end
end Entropy
