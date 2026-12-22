import Entropy.Matrix.GraphTransfer

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra Matrix Filter
open scoped InnerProductSpace ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 900000
attribute [local instance] vpGroup vpSpace
variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [Nontrivial L] (B : VonNeumannAlgebra H) (v : H)
  (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
  (J : WithLp 2 (H × ψ.GNS) →L[ℂ] L) (W : StandardSubspace L)
local notation "Ω" => cyclicVector (M := vnData B) ψ

theorem relative_log_transfer (h : preservesGraph J (relativeTomitaGraph B v ψ) W)
    (n : ℕ) (x : H) :
    standardLogApprox W n (J (firstColumn x)) = J (firstColumn (modularLogApprox B v ψ n x)) := by
  have ha := modular_contraction_bounds B v ψ
  have hb := standard_resolvent_bounds W
  exact cfc_intertwine_on _ _ (J.comp firstColumn) ha.1.isSelfAdjoint hb.1.isSelfAdjoint
    (graph_resolvent_transfer J _ W h (fun _ _ => relative_graph_rotate B v ψ))
    (positive_contraction_spectrum _ ha.1 ha.2) (positive_contraction_spectrum _ hb.1 hb.2)
    (log_window_continuous n) x

theorem relative_rate_transfer (h : preservesGraph J (relativeTomitaGraph B v ψ) W)
    (hv : ∀ x, ⟪J (firstColumn v),J (firstColumn x)⟫_ℝ = ⟪v,x⟫_ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c^2 * (ψ (star a * a)).re)
    (d : ℝ) (hl : Tendsto (fun n => ⟪v,modularLogApprox B v ψ n v⟫_ℝ) atTop (𝓝 d)) :
    phaseRate (J (firstColumn v)) (modularPhase W) d := by
  obtain ⟨u,hu⟩ := dominated_graph_witness B v ψ c hc hd
  have hm : toLp 2 (v,Ω) ∈ relativeTomitaGraph B v ψ := by
    have hh := relative_core_mem B v ψ 1
    change toLp 2 (v,ψ.gnsStarAlgHom (star 1) Ω) ∈ relativeTomitaGraph B v ψ at hh
    simpa only [star_one,map_one,ContinuousLinearMap.one_apply] using hh
  refine phase_rate_of_window_limit W _ (graph_absolute_transfer J _ W h
    (fun _ _ => relative_graph_rotate B v ψ) v Ω u hm hu) ?_
  simp_rw [relative_log_transfer B v ψ J W h,hv]
  exact hl

theorem trace_rate_transfer [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C : VonNeumannAlgebra H} (f : Matrix ι ι ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hf : representsFactor A f) (hv : ‖v‖ = 1) (h : A ≤ C.commutant)
    (z : Matrix ι ι ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace ι (single i j 1))
    (P : WithLp 2 (H × (productPositive f v (A ⊔ C) z).GNS) →L[ℂ] L)
    (hp : preservesGraph P (relativeTomitaGraph (A ⊔ C) v (productPositive f v (A ⊔ C) z)) W)
    (he : ∀ x, ⟪P (firstColumn v),P (firstColumn x)⟫_ℝ = ⟪v,x⟫_ℝ) :
    phaseRate (P (firstColumn v)) (modularPhase W) (siteDivergence f v (A ⊔ C)) :=
  relative_rate_transfer _ _ _ P W hp he (Fintype.card ι) (by positivity)
    (product_domination _ v f z hz) _
    (trace_log_converges f hf v hv h z (product_factorizes f hf h v z (siteTrace ι) hz))
end
end Entropy
