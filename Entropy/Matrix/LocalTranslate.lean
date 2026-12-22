import Entropy.Matrix.AsymptoticEigen
import Entropy.Matrix.LocalEigen
import Entropy.Matrix.Separated

namespace Entropy
open Filter Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (q : I → ℝ)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)

theorem cofinite_disjoint (A B : Finset G) :
    ∀ᶠ g in cofinite, Disjoint A (B.map (Equiv.mulLeft g).toEmbedding) := by
  let F := (A ×ˢ B).image (fun p => p.1*p.2⁻¹)
  filter_upwards [F.finite_toSet.compl_mem_cofinite] with g hg
  apply Finset.disjoint_left.mpr
  intro z hz h
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp h
  exact hg (Finset.mem_image.mpr ⟨(g*b,b),Finset.mem_product.mpr ⟨hz,hb⟩,mul_inv_cancel_right g b⟩)

theorem translated_blocks (s : SiteUnits G I T)
    (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
    (β : G → T ≃⋆ₐ[ℂ] T)
    (hs : ∀ g a i k, s.unit (g*a) i k = β g (s.unit a i k))
    (A B : Finset G) (X : Matrix (Config A I) (Config A I) ℂ)
    (Y : Matrix (Config B I) (Config B I) ℂ) :
    ∀ᶠ g in cofinite, Commute (j A X) (β g (j B Y)) := by
  filter_upwards [cofinite_disjoint A B] with g hg
  induction Y using Matrix.induction_on' with
  | h_zero => rw [map_zero,map_zero]; exact Commute.zero_right _
  | h_add U V h k => rw [map_add,map_add]; exact h.add_right k
  | h_std_basis i k z =>
    rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
      map_smul,hj,map_smul,← tensorWord_shift s (Equiv.mulLeft g) (β g) (hs g)]
    exact (word_commutes_block s j hj hg _ _ X).symm.smul_right _

theorem eigen_covariant (M : VonNeumannAlgebra H) (U : H ≃ₗᵢ[ℂ] H) (hf : U ξ = ξ)
    (hn : ∀ a, a ∈ M ↔ U.conjStarAlgEquiv a ∈ M)
    {x : H →L[ℂ] H} {t : ℝ} (hx : stateEigen M ξ t x) :
    stateEigen M ξ t (U.conjStarAlgEquiv x) := by
  have he (a : H →L[ℂ] H) : vecForm ξ (U.conjStarAlgEquiv a) = vecForm ξ a := by
    change ⟪ξ,U (a (U.symm ξ))⟫_ℂ = _
    rw [show U.symm ξ = ξ from U.symm_apply_eq.mpr hf.symm]
    exact (congrArg (fun y => ⟪y,U (a ξ)⟫_ℂ) hf.symm).trans (U.inner_map_map _ _)
  refine ⟨(hn x).mp hx.1,fun b hb => ?_⟩
  obtain ⟨a,ha⟩ := U.conjStarAlgEquiv.surjective b
  change U.conjStarAlgEquiv a = b at ha
  subst b
  rw [← map_mul,← map_mul,he,he,hx.2 a ((hn a).mpr hb)]

end
end Entropy
