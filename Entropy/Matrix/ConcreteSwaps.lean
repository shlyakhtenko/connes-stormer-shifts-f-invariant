import Entropy.Matrix.RightBlocks
import Entropy.Matrix.TestSwaps

namespace Entropy
open MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure π)) K)
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L)) {Ω : L}
  (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω)

variable {I G : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)


variable [Nonempty I] [Nontrivial T]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
    (stateCentralizer (normalClosure π) m.ξ).toStarSubalgebra)
  (X : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))

abbrev rightCentral (a : (stateCentralizer (normalClosure π) m.ξ).toStarSubalgebra) :=
  normalRight π m Y Z (centralElement (normalClosure π) m.ξ a)

theorem concrete_swaps (V : Set G) (N : VonNeumannAlgebra L)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range)
    (t : I → I → ℝ) (he : ∀ x i k, stateEigen (normalClosure π) m.ξ (t i k)
      (π (S.site x (b (Matrix.single i k 1)))))
    (ω : T →L[ℂ] ℂ) (q : I → ℂ)
    (hω : ∀ a, ⟪m.ξ,π a m.ξ⟫_ℂ = ω a)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if i = k then configMass q i else 0)
    (hn : N ≤ (sitesJoin (rightSites S Y b) V).commutant)
    (hl : ∀ a, X a ∈ (sitesJoin (rightSites S Y b) V).commutant)
    (hx : ∀ a, X a ∈ N.commutant)
    (hv : ∀ a, X (centralElement M ξ a) Ω = rightCentral π m Y Z (θ a) Ω) :
    MirrorSwaps (rightSites S Y b) Ω V N
      (testLeft M ξ _ _ θ (leftSites S π) X)
      (testRight M ξ _ _ θ (leftSites S π) (rightCentral π m Y Z)) LocalTest.support := by
  let u := fun x => (S.site x).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b)
  let d := fun x => π.comp (u x)
  let f := fun x => transposedBlock Y (u x)
  have hd (x) : representsFactor (leftSites S π x) (d x) := by
    intro z
    rw [(left_site_image S π).local_range]
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨b.symm a,?_⟩
      change π (S.site x (b (b.symm a))) = _
      rw [b.apply_symm_apply]
    rintro ⟨a,rfl⟩
    exact ⟨b a,rfl⟩
  refine test_swaps M ξ _ _ θ (leftSites S π) X (rightCentral π m Y Z) Ω V N
    (rightSites S Y b) d f hd (fun x => represented_block _) (left_sites_commute S π)
    (right_commuting S Y b) t he (normalRight π m Y Z) (normalRight_mul π m Y Z)
    (fun x i k => normalRight_unit π m Y Z S b x i k _ rfl) (fun _ => rfl)
    (fun A => normalRight_block π m Y Z S b A (j A) (hj A)) ?_ hn hl hx hv
  intro x _ y _ hxy a c
  exact right_pair_state π m Y Z S b ω q hω hp x y hxy (b a.transpose) (b c.transpose)

end
end Entropy
