import Entropy.Matrix.SumProduct

namespace Entropy
open Matrix MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (d : κ → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  (p : κ → ℝ) (D : ∀ a, Density (d a))
  {G : Type} [Group G] [DecidableEq G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def SumBernoulli (V : VonNeumannAlgebra H) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (ξ : H) : Prop :=
  ∃ j : G → ((sumAlgebra d).carrier →⋆ₐ[ℂ] (H →L[ℂ] H)),
    (∀ g, Function.Injective (j g)) ∧
    (∀ a, a ∈ V.commutant ↔ ∀ g X, Commute (j g X) a) ∧
    (∀ g X, ∃ y : V.toStarSubalgebra, y.val = j g X ∧
      ∀ h, (α h y : V.toStarSubalgebra).val = j (h * g) X) ∧
    ∃ hc : ∀ g h, g ≠ h → ∀ X Y, Commute (j g X) (j h Y),
      ∀ (A : Finset G) (X : G → sumAlgebra d),
        ⟪ξ,(A.noncommProd (fun g => j g (X g)) (fun i _ k _ hik => hc i k hik _ _)) ξ⟫_ℂ =
          ∏ g ∈ A, sumState d p D (X g)

variable {T : AlgebraData} [Nontrivial T] [Nonempty (Σ a, d a)]
  (S : TensorSystem G T) (b : Matrix (Σ a, d a) (Σ a, d a) ℂ ≃⋆ₐ[ℂ] S.base)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : Channel T T)

theorem sum_bernoulli_model
    (hP : ∀ A (i k : Config A (Σ a, d a)),
      P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        tensorWord (labelUnits Sigma.fst S b) i k)
    (ξ : H) (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (h1 : ω 1 = 1)
    (hp : ∀ A (i k : Config A (Σ a, d a)),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if i = k then configMass (fun j => (sumWeights d p D j : ℂ)) i else 0) :
    let V := pinchedClosure π P
    ∀ (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
      (∀ x, (φ x : V.toStarSubalgebra).val = π (P x)) →
      (∀ g x, φ (S.shift g x) = α g (φ x)) →
      SumBernoulli d p D V α ξ := by
  intro V φ α hφ he
  let e := sumEigenEquiv d D
  let f := fun g => (π.comp (S.site g)).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b)
  let j := fun g => ((f g).comp (blockEmbed d)).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) e)
  have hc (g h : G) (hne : g ≠ h) (X Y : sumAlgebra d) : Commute (j g X) (j h Y) :=
    (S.commute g h hne (b (blockEmbed d (e X))) (b (blockEmbed d (e Y)))).map π
  refine ⟨j,?_,?_,?_,hc,?_⟩
  · intro g
    have hz : π 0 ≠ π 1 := by
      intro h
      have ht := hw 0
      rw [h,hw,h1,map_zero] at ht
      exact one_ne_zero ht
    letI : Nontrivial (H →L[ℂ] H) := ⟨⟨_,_,hz⟩⟩
    have hf : Function.Injective (f g) := RingHom.injective (f g).toRingHom
    intro X Y h
    have hh : blockEmbed d (e X) = blockEmbed d (e Y) := hf h
    apply e.injective
    funext a
    ext i k
    exact (blockDiagonal'_apply_eq (e X) a i k).symm.trans
      ((congrArg (fun M => M (Sigma.mk a i) (Sigma.mk a k)) hh).trans
        (blockDiagonal'_apply_eq (e Y) a i k))
  · intro a
    rw [show V.commutant = pinchedCommutant π P from VonNeumannAlgebra.commutant_commutant _,
      sum_site_commutant S π P d b hP]
    exact ⟨fun h g X => h g (e X),fun h g X => by
      obtain ⟨Y,rfl⟩ := e.surjective X
      exact h g Y⟩
  · intro g X
    have hx (k : G) : (φ (S.site k (b (blockEmbed d (e X)))) : V.toStarSubalgebra).val =
        j k X := by
      rw [hφ,pinched_site Sigma.fst S b P hP,pinch_embed]
      rfl
    refine ⟨_,hx g,fun h => ?_⟩
    rw [← he,S.shifted]
    exact hx _
  · intro A X
    have ht := hw (A.noncommProd (fun g => S.site g (b (blockEmbed d (e (X g)))))
      (fun i _ k _ hik => S.commute i k hik _ _))
    rw [map_noncommProd] at ht
    exact ht.trans (sum_product_state d p D S b ω h1 hp A X)

end
end Entropy
