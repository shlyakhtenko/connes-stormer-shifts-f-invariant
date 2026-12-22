import Entropy.Matrix.BlockFlip
import Entropy.Matrix.LocalTranslate

namespace Entropy
open Matrix Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [Infinite G] [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)

theorem local_shift_implementer (s : SiteUnits G I T)
    (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
    (β : G → T ≃⋆ₐ[ℂ] T)
    (hs : ∀ g a i k, s.unit (g*a) i k = β g (s.unit a i k))
    (U : G → H ≃ₗᵢ[ℂ] H) (hf : ∀ g, U g ξ = ξ)
    (hu : ∀ g a, (U g).conjStarAlgEquiv (π a) = π (β g a))
    (hn : ∀ g a, a ∈ normalClosure π ↔ (U g).conjStarAlgEquiv a ∈ normalClosure π)
    (A : Finset G) (t : Config A I → Config A I → ℝ)
    (he : ∀ i k, stateEigen (normalClosure π) ξ (t i k) (π (j A (single i k 1)))) (g : G) :
    ∃ u ∈ stateCentralizer (normalClosure π) ξ, u ∈ unitary (H →L[ℂ] H) ∧
      ∀ X, u * π (j A X) * star u = π (β g (j A X)) := by
  let F := π.comp (j A)
  let D := fun a => (π.comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (β a))).comp (j A)
  have hD (a i k) : stateEigen (normalClosure π) ξ (t i k) (siteUnit (D a) i k) := by
    change stateEigen _ _ _ (π (β a (j A (single i k 1))))
    rw [← hu]
    exact eigen_covariant ξ _ _ (hf a) (hn a) (he i k)
  obtain ⟨b,h₁,h₂⟩ := ((cofinite_disjoint A A).and
    (cofinite_disjoint (A.map (Equiv.mulLeft g).toEmbedding) A)).exists
  have hF (i k l m) : Commute (siteUnit F i k) (siteUnit (D b) l m) := by
    change Commute (π (j A (single i k 1))) (π (β b (j A (single l m 1))))
    rw [hj,hj,← tensorWord_shift s (Equiv.mulLeft b) (β b) (hs b)]
    exact (disjoint_words s h₁ _ _ _ _).map π
  have hB (i k l m) : Commute (siteUnit (D b) i k) (siteUnit (D g) l m) := by
    change Commute (π (β b (j A (single i k 1)))) (π (β g (j A (single l m 1))))
    rw [hj,hj,← tensorWord_shift s (Equiv.mulLeft b) (β b) (hs b),
      ← tensorWord_shift s (Equiv.mulLeft g) (β g) (hs g)]
    exact (disjoint_words s h₂.symm _ _ _ _).map π
  let u := blockFlip (D b) (D g) * blockFlip F (D b)
  have hc := (stateCentralizer (normalClosure π) ξ).mul_mem
    (blockFlip_central (D b) (D g) _ ξ t (hD b) (hD g))
    (blockFlip_central F (D b) _ ξ t he (hD b))
  have hw : u ∈ unitary (H →L[ℂ] H) := (unitary _).mul_mem
    (blockFlip_unitary _ _ hB) (blockFlip_unitary _ _ hF)
  refine ⟨u,hc,hw,?_⟩
  intro X
  have e : u * F X = D g X * u := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X Y h k => rw [map_add,map_add,mul_add,add_mul,h,k]
    | h_std_basis i k z =>
      rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
        map_smul,map_smul,mul_smul_comm,smul_mul_assoc]
      congr 1
      change u * siteUnit F i k = siteUnit (D g) i k * u
      unfold u
      rw [mul_assoc,blockFlip_intertwine _ _ hF,← mul_assoc,blockFlip_intertwine _ _ hB,mul_assoc]
  change u * F X * star u = D g X
  rw [e,mul_assoc,hw.2,mul_one]

end
end Entropy
