import Entropy.Matrix.SubsetCentral
import Entropy.Matrix.TracialAbelian
namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem marginal_limit {A : AlgebraData}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    {ξ : H} {Ω : K} (Z : NormalRealization π ρ ξ Ω)
    (hg : DenseRange (fun a => π a ξ)) (ho : oppositeCyclic (normalClosure π) ξ)
    (D : I → K →L[ℂ] K) (hc : ∀ i a, Commute (Z.act a) (D i))
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ i, D i (ρ a Ω) = z} : Set K))
    (a : ℕ → (normalClosure π).toStarSubalgebra) (u : (normalClosure π).toStarSubalgebra)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (hz : Tendsto (fun n => ‖Z.act u Ω - Z.act (a n) Ω‖) atTop (𝓝 0)) :
    ∀ v, Tendsto (fun n => Z.act (a n) v) atTop (𝓝 (Z.act u v)) := by
  have hb (n) : ‖u-a n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [ha n])
  have h := marginal_strong_zero π ρ Z hg ho D hc hd (fun n => u-a n) hb (by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [← ContinuousLinearMap.sub_apply,← map_sub,coupled_orbit_norm _ ξ Z.act Ω Z.state] using hz)
  intro v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [map_sub,ContinuousLinearMap.sub_apply,norm_sub_rev] using
    (tendsto_zero_iff_norm_tendsto_zero.mp (h v))

variable {T : AlgebraData} (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure π)) K)

theorem opposite_element_norm (a : (normalClosure π).toStarSubalgebra) :
    ‖oppositeElement π m a‖ ≤ ‖a‖ := by
  have hn (v : K) : ‖m.J v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),m.anti,norm_sq_eq_re_inner (𝕜 := ℂ)]
  change ‖mirror m (star a.val)‖ ≤ ‖a.val‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [mirror_apply,hn]
  simpa only [norm_star,hn] using (star a.val).le_opNorm (m.J v)


theorem opposite_chart_separating (ho : oppositeCyclic (normalClosure π) m.ξ) :
    oppositeCyclic (normalClosure (oppositeChart m π)) m.ξ := by
  have he : DenseRange m.J := (show Function.Surjective m.J from
    fun z => ⟨m.J z,m.invol z⟩).denseRange
  intro z
  apply closure_mono _ ((he.comp ho (anti_continuous m.J m.anti)) z)
  rintro _ ⟨a,rfl⟩
  have h : mirror m a.val ∈ (normalClosure (oppositeChart m π)).commutant := by
    rw [normalClosure,commutant_commutant,opposite_chart_commutant,mirror_invol]
    have ha : a.val ∈ (normalClosure π).commutant := a.property
    exact (show (normalClosure π).commutant ≤ representationCommutant π by
      unfold normalClosure; rw [commutant_commutant]) ha
  exact ⟨⟨_,h⟩,by change mirror m a.val m.ξ = _; rw [mirror_apply,m.fixed]; rfl⟩
end
end Entropy
