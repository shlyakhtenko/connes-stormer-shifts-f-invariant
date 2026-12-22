import Entropy.Matrix.ConcreteSwaps
import Entropy.Matrix.StandardSites
import Entropy.Matrix.RightSubsets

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


/-- Lemma 6.3. The index a runs over the source centralizer. The support
condition is imposed on θ a in the target product, including for infinite A. -/
theorem standard_coupling (V : Set G) (hV : V.Infinite)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range)
    (t : I → I → ℝ) (he : ∀ x i k, stateEigen (normalClosure π) m.ξ (t i k)
      (π (S.site x (b (Matrix.single i k 1)))))
    (ω : T →L[ℂ] ℂ) (q : I → ℂ)
    (hω : ∀ a, ⟪m.ξ,π a m.ξ⟫_ℂ = ω a)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if i = k then configMass q i else 0)
    (hg : DenseRange (fun a => π a m.ξ)) (hΩ : ‖Ω‖ = 1)
    (hc : ∀ x y, Commute (X x) (Z.act y))
    (hjoint : Dense (Submodule.span ℂ {z | ∃ a, ∃ i, X i (Y a Ω) = z} : Set L))
    (hv : ∀ a, X (centralElement M ξ a) Ω = rightCentral π m Y Z (θ a) Ω)
    (hd : DenseRange (fun a : (((normalClosure (M := vnData M) X ⊔
      sitesJoin (rightSites S Y b) V).commutant) ⊔ sitesJoin (rightSites S Y b) V).toStarSubalgebra =>
        a.val Ω)) :
    StandardOnSites (rightSites S Y b) Ω V
      (normalClosure (M := vnData M) X ⊔ sitesJoin (rightSites S Y b) V).commutant
      (fun a => X (centralElement M ξ a)) (fun a => rightCentral π m Y Z (θ a))
      (fun A => {a | (θ a).val ∈ sitesJoin (leftSites S π) A}) := by
  let P := rightSites S Y b
  let B := normalClosure (M := vnData M) X
  let N := (B ⊔ sitesJoin P V).commutant
  have hn : N ≤ (sitesJoin P V).commutant := vn_commute_mono le_sup_right
  have hx (a) : X a ∈ N.commutant := by
    unfold N
    rw [commutant_commutant]
    exact (show B ≤ B ⊔ sitesJoin P V from le_sup_left) (normalClosure_contains (M := vnData M) X a)
  have hl (a) : X a ∈ (sitesJoin P V).commutant := by
    apply commute_sites
    intro x _
    apply mem_commutant_iff.mpr
    intro z hz
    obtain ⟨u,rfl⟩ := ((right_site_image S Y b).local_range x z).mp hz
    rw [← Z.local_eq]
    exact (hc a _).symm.eq
  have h := concrete_swaps π m Y Z S b M ξ θ X V N j hj t he ω q hω hp hn hl hx hv
  refine standard_on_sites _ _ _ _ _ _ _ _ _ _ h hΩ hV hd (fun a => hl _) (fun a => hx _) ?_ hv ?_
  · intro A a ha
    exact normalRight_sites π m Y Z S b X hg (fun i y => (hc i y).symm) hjoint A
      (centralElement _ _ (θ a)) ha
  intro A i hi
  exact ⟨i.elem,sitesJoin_mono _ hi i.local_mem,rfl,rfl⟩

end
end Entropy
