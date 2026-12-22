import Entropy.Matrix.FiniteConditioning
import Entropy.Matrix.CouplingLimits

namespace Entropy
open Matrix Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace Kronecker
noncomputable section
set_option maxHeartbeats 900000
variable {G I J H L K : Type} [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D M : AlgebraData}
  {p : VectorPairing D L} {q : VectorPairing M K} {w : I → ℝ} {t : J → ℝ}
  {z : ChannelFamily D (fun U : Finset G => Config U I)}
  {r : ChannelFamily M (fun U : Finset G => Config U J)}

theorem coupling_marginal_entropies (a : LocalEntropyLaw p w z) (b : LocalEntropyLaw q t r)
    (μ : D → ℂ) (τ : M → ℂ)
    (hp : ∀ x y, p.form x y = μ (x*y)) (hq : ∀ x y, q.form x y = τ (x*y))
    (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ x, τ (θ x) = μ x)
    (Ω : H) (hn : ‖Ω‖ = 1)
    (f : ∀ U, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (g : ∀ U, Matrix (Config U J) (Config U J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hω : ∀ U V E F, ⟪Ω,f U E (g V F Ω)⟫_ℂ = τ (θ (z.ch U E) * r.ch V Fᵀ))
    (A B : Finset G) :
    vonEntropy (vectorDensity (f A) Ω hn) = size A * spectralSum w ∧
    vonEntropy (vectorDensity (g B) Ω hn) = size B * spectralSum t := by
  let d := fun A B => jointDensity q (transportChannel θ (z.ch A)) (r.ch B)
  have hi (x y : D) : q.form (θ x) (θ y) = p.form x y := by rw [hq,← map_mul,ht,hp]
  let D := d A B
  have hD (E F) : (D.matrix * (E ⊗ₖ F)).trace = ⟪Ω,f A E (g B F Ω)⟫_ℂ := by
    rw [hω]
    have h := pairing_trace q (transportChannel θ (z.ch A)) (r.ch B) E Fᵀ
    rw [transpose_transpose,hq] at h
    exact h
  have ha : vectorDensity (f A) Ω hn = marginalA D := by
    apply density_ext
    ext i k
    have he := hD (single k i 1) 1
    rw [trace_localA,map_one,ContinuousLinearMap.one_apply,← vector_density_eval Ω hn,
      trace_mul_single,trace_mul_single] at he
    simpa using he.symm
  have hb : vectorDensity (g B) Ω hn = marginalB D := by
    apply density_ext
    ext i k
    have he := hD 1 (single k i 1)
    rw [trace_localB,map_one,ContinuousLinearMap.one_apply,← vector_density_eval Ω hn,
      trace_mul_single,trace_mul_single] at he
    simpa using he.symm
  rw [ha,hb]
  constructor
  · unfold D d
    rw [pairing_fixed_left q _ _ (transportChannel θ (z.ch A)),transport_joint θ p q hi]
    exact a.marginal A
  · unfold D d
    rw [marginal_entropy_exchange q b.symm,pairing_fixed_left q _ _ (r.ch B)]
    exact b.marginal B

end
end Entropy
