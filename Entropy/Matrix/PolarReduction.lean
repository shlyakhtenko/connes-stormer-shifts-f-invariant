import Entropy.Matrix.ArcTest

namespace Entropy
open VonNeumannAlgebra ClosedSubmodule Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (M : VonNeumannAlgebra H) (ξ : H)

variable (hc : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
  (hs : ∀ a ∈ M, a ξ = 0 → a = 0)


local notation "S" => orbitStandard M ξ hc hs
local notation "C" => tomitaDifference S
local notation "A" => tomitaSum S
local notation "B" => tomitaComplement S

omit [Nontrivial H] in
theorem polar_mirror_invol (T : StandardSubspace H) (x : H →L[ℂ] H) :
    polarMirror T (polarMirror T x) = x := by
  ext v
  change polarJ T (polarJ T (x (polarJ T (polarJ T v)))) = x v
  rw [polar_invol,polar_invol]

theorem polar_inclusion (hr : arcsineRecovery S) {b : H →L[ℂ] H} (hb : b ∈ M.commutant) :
    polarMirror S b ∈ M := by
  let z : M.commutant.toStarSubalgebra := ⟨b,hb⟩
  let u := realPart z
  let v := imaginaryPart z
  have e : u.val.val + Complex.I • v.val.val = b :=
    congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  have h (a : selfAdjoint M.commutant.toStarSubalgebra) : polarMirror S a.val.val ∈ M :=
    polar_mem_of_recovery M ξ hc hs hr _ a.val.property (congrArg Subtype.val a.property.star_eq)
  have he : polarMirror S b = polarMirror S u.val.val +
      (-Complex.I) • polarMirror S v.val.val := by
    rw [← e]
    ext w
    change polarJ S (u.val.val (polarJ S w) + Complex.I • v.val.val (polarJ S w)) = _
    rw [map_add,map_smulₛₗ,Complex.conj_I]
    rfl
  rw [he]
  exact M.toStarSubalgebra.add_mem (h u) (M.toStarSubalgebra.smul_mem (h v) _)

theorem polar_commutant_of_recovery (hr : ∀ T : StandardSubspace H, arcsineRecovery T)
    (x : H →L[ℂ] H) : polarMirror S x ∈ M.commutant ↔ x ∈ M := by
  constructor
  · intro hx
    have h := polar_inclusion M ξ hc hs (hr _) hx
    rwa [polar_mirror_invol] at h
  intro hx
  have h := polar_inclusion M.commutant ξ (separating_opposite_cyclic M ξ hs)
    (commutant_separating M ξ hc) (hr _) ((commutant_commutant M).ge hx)
  rw [dual_standard M ξ hc hs] at h
  have he : polarMirror (S).symplComp x = polarMirror S x := by
    ext v
    change polarJ (S).symplComp (x (polarJ (S).symplComp v)) = _
    rw [dual_polar,dual_polar]
    rfl
  rwa [he] at h

theorem polar_model_of_recovery (hr : ∀ T : StandardSubspace H, arcsineRecovery T)
    (hn : ⟪ξ,ξ⟫_ℂ = 1) :
    ∃ m : ModularModel (vnData M) H, m.ξ = ξ ∧
      (∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x) ∧ m.J = polarJ S := by
  let m : ModularModel (vnData M) H := {
    ξ := ξ
    norm := hn
    act := {
      toFun := fun a => a.val.toLinearMap
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    one := by intros; rfl
    mul := by intros; rfl
    adjoint := by
      intro a x y
      change ⟪x,(star a.val) y⟫_ℂ = ⟪a.val x,y⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    J := polarJ S
    invol := polar_invol S
    anti := polar_anti S
    fixed := orbit_polar_fixed M ξ hc hs
    commute := by
      intro a b v
      have h := (polar_commutant_of_recovery M ξ hc hs hr b.val).mpr b.property
      exact DFunLike.congr_fun (mem_commutant_iff.mp h a.val a.property) v }
  exact ⟨m,rfl,fun _ _ => rfl,rfl⟩

end
end Entropy
