import Entropy.Matrix.FiniteConditioning
import Entropy.Matrix.CouplingLimits

namespace Entropy
open Matrix Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace Kronecker
noncomputable section
set_option maxHeartbeats 900000
variable {G I J H L K : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D M : AlgebraData}
  {p : VectorPairing D L} {q : VectorPairing M K} {w : I → ℝ} {t : J → ℝ}
  {z : ChannelFamily D (fun U : Finset G => Config U I)}
  {r : ChannelFamily M (fun U : Finset G => Config U J)}

/-- Lemma 6.1 with the two block representations of the coupling. -/
theorem local_coupling_entropy (a : LocalEntropyLaw p w z) (b : LocalEntropyLaw q t r)
    (μ : D → ℂ) (τ : M → ℂ)
    (hp : ∀ x y, p.form x y = μ (x*y)) (hq : ∀ x y, q.form x y = τ (x*y))
    (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ x, τ (θ x) = μ x)
    (Ω : H) (hn : ‖Ω‖ = 1)
    (X Y : Finset G → VonNeumannAlgebra H) (hx : Monotone X) (hy : Monotone Y)
    (hc : sSup (Set.range X) ≤ (sSup (Set.range Y)).commutant)
    (f : ∀ U, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (g : ∀ U, Matrix (Config U J) (Config U J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hf : ∀ U, representsFactor (X U) (f U)) (hg : ∀ U, representsFactor (Y U) (g U))
    (hω : ∀ U V E F, ⟪Ω,f U E (g V F Ω)⟫_ℂ = τ (θ (z.ch U E) * r.ch V Fᵀ))
    (U : Finset G) :
    size U * spectralSum w + factorEntropy Ω (X U) (sSup (Set.range Y)) = eigenEntropy w U ∧
    size U * spectralSum t + factorEntropy Ω (Y U) (sSup (Set.range X)) = eigenEntropy t U := by
  let d := fun A B => jointDensity q (transportChannel θ (z.ch A)) (r.ch B)
  have hi (x y : D) : q.form (θ x) (θ y) = p.form x y := by rw [hq,← map_mul,ht,hp]
  have hX (A) := (show X A ≤ sSup (Set.range X) from le_sSup (Set.mem_range_self A)).trans hc
  have hY (B) := (show Y B ≤ sSup (Set.range Y) from le_sSup (Set.mem_range_self B)).trans
    (vn_commute_flip hc)
  have he (A B) :
      factorEntropy Ω (X A) (Y B) = vonEntropy (d A B) - size B * spectralSum t ∧
      factorEntropy Ω (Y B) (X A) = vonEntropy (d A B) - size A * spectralSum w := by
    have hAB := (hX A).trans (vn_commute_mono (show Y B ≤ sSup (Set.range Y) from
      le_sSup (Set.mem_range_self B)))
    have h := finite_conditioning Ω hn (f A) (g B) (hf A) (hg B) hAB (d A B) (by
      intro E F
      rw [hω]
      have h := pairing_trace q (transportChannel θ (z.ch A)) (r.ch B) E Fᵀ
      rw [transpose_transpose,hq] at h
      exact h)
    have ha : vonEntropy (marginalA (d A B)) = size A * spectralSum w := by
      unfold d
      rw [pairing_fixed_left q _ _ (transportChannel θ (z.ch A)),transport_joint θ p q hi]
      exact a.marginal A
    have hb : vonEntropy (marginalB (d A B)) = size B * spectralSum t := by
      unfold d
      rw [marginal_entropy_exchange q b.symm,pairing_fixed_left q _ _ (r.ch B)]
      exact b.marginal B
    rw [ha,hb] at h
    exact h
  obtain ⟨_,hl,hr⟩ := trace_coupling_limits a b μ τ hp hq θ ht U
  have hx' := partition_conditioning Ω hn (X U) ⟨_,inferInstance,inferInstance,inferInstance,
    f U,hf U⟩ Y hy _ rfl (hX U)
  have hy' := partition_conditioning Ω hn (Y U) ⟨_,inferInstance,inferInstance,inferInstance,
    g U,hg U⟩ X hx _ rfl (hY U)
  have h₁ := tendsto_nhds_unique hx' (hl.congr (fun V => (he U V).1.symm))
  have h₂ := tendsto_nhds_unique hy' (hr.congr (fun V => (he V U).2.symm))
  constructor <;> linarith

end
end Entropy
