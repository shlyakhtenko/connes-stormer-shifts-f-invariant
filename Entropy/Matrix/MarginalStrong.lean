import Entropy.Matrix.StandardCoupling
import Entropy.Matrix.TracialAbelian
namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
theorem bounded_zero_closed (T : ℕ → H →L[ℂ] H) (ht : ∀ n, ‖T n‖ ≤ 2) :
    IsClosed {z | Tendsto (fun n => T n z) atTop (𝓝 0)} := by
  apply isClosed_of_closure_subset
  intro z hz
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hz (ε/4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/2) (by positivity)] with n hn
  have h := (T n).le_opNorm (z-w)
  rw [map_sub] at h
  rw [dist_eq_norm] at hw'
  refine (dist_triangle (T n z) (T n w) 0).trans_lt ?_
  rw [dist_eq_norm (T n z)]
  exact add_lt_add (h.trans_lt (by nlinarith [ht n,norm_nonneg (z-w)] :
    ‖T n‖ * ‖z-w‖ < ε/2)) hn |>.trans_le (by linarith)

theorem marginal_strong_zero {A : AlgebraData}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    {ξ : H} {Ω : K} (Z : NormalRealization π ρ ξ Ω)
    (hg : DenseRange (fun a => π a ξ)) (ho : oppositeCyclic (normalClosure π) ξ)
    (D : I → K →L[ℂ] K) (hc : ∀ i a, Commute (Z.act a) (D i))
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ i, D i (ρ a Ω) = z} : Set K))
    (a : ℕ → (normalClosure π).toStarSubalgebra)
    (ha : ∀ n, ‖a n‖ ≤ 2) (hz : Tendsto (fun n => (a n).val ξ) atTop (𝓝 0)) :
    ∀ v, Tendsto (fun n => Z.act (a n) v) atTop (𝓝 0) := by
  have h (z : H) : Tendsto (fun n => (a n).val z) atTop (𝓝 0) := by
    refine DenseRange.induction_on ho z (bounded_zero_closed (fun n => (a n).val) ha) ?_
    intro b
    have e := (b.val.continuous.tendsto _).comp hz
    simp only [Function.comp_def,map_zero] at e
    exact e.congr fun n => DFunLike.congr_fun
      (mem_commutant_iff.mp b.property _ (a n).property).symm ξ
  obtain ⟨W,hW,hw⟩ := marginal_intertwiners π ρ Z hg D hc hd
  apply induced_induction (normalClosure π) W hW
    (P := fun z => Tendsto (fun n => Z.act (a n) z) atTop (𝓝 0))
    (bounded_zero_closed _ (fun n => (NonUnitalStarAlgHom.norm_apply_le Z.act _).trans (ha n)))
  · simp
  · intro x y hx hy
    simpa using hx.add hy
  · intro r x hx
    simpa using hx.const_smul r
  intro i x
  simpa only [Function.comp_def,hw,map_zero] using ((W i).continuous.tendsto _).comp (h x)
end
end Entropy
