import Entropy.Matrix.ConjugacyLocal
import Entropy.Matrix.CouplingMarginals
import Entropy.Matrix.CouplingOrbit
import Entropy.Matrix.ExchangeErrors

namespace Entropy
open FreeGroup MulOpposite Matrix Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace Kronecker
noncomputable section
set_option maxHeartbeats 2500000
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {I J L K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D M A B : AlgebraData}
  {p : VectorPairing D L} {q : VectorPairing M K} {w : I → ℝ} {t : J → ℝ}

/-- Cyclicity in Proposition 6.2 from the two exchange laws and the conditional sum inequality. -/
theorem free_coupling_cyclicity
  {z : ChannelFamily D (fun U : Finset (FreeGroup ι) => Config U I)}
  {r : ChannelFamily M (fun U : Finset (FreeGroup ι) => Config U J)}
    (a : LocalEntropyLaw (G := (FreeGroup ι)) p w z) (b : LocalEntropyLaw (G := (FreeGroup ι)) q t r)
    (μ : D → ℂ) (τ : M → ℂ)
    (hp : ∀ x y, p.form x y = μ (x*y)) (hq : ∀ x y, q.form x y = τ (x*y))
    (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ x, τ (θ x) = μ x)
    (u : Channel A D) (v : Channel B M) (S : TensorSystem (FreeGroup ι) A) (T : TensorSystem (FreeGroup ι) B)
    (j : ∀ U, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A)
    (k : ∀ U, Matrix (Config U J) (Config U J) ℂ →⋆ₐ[ℂ] B)
    (hj : ∀ U, (j U).range = (S.incl U).range) (hk : ∀ U, (k U).range = (T.incl U).range)
    (hz : ∀ U E, z.ch U E = u (j U E)) (hr : ∀ U F, r.ch U F = v (k U F))
    (hrank : 1 < Fintype.card ι)
    (hw : ∀ i, 0 < w i) (ht' : ∀ i, 0 < t i)
    (hw1 : ∑ i, w i = 1) (ht1 : ∑ i, t i = 1)
    (F P : Finset ((FreeGroup ι) ⊕ (FreeGroup ι)) → ℝ) (c d : Finset (FreeGroup ι) → ℝ)
    (hpos : 0 ≤ f (fun U => pairEval F U U) + f (fun U => pairEval P U U)) :
    let φ := transportChannel θ u
    let Ω := couplingVector q φ v
    let X := couplingLeftHom q φ v
    let Y : (oppositeData B).carrier →⋆ₐ[ℂ] (couplingSpace q φ v →L[ℂ] couplingSpace q φ v) :=
      couplingRightHom q φ v
    let l := fun U => X.comp (j U)
    let m := fun U => transposedBlock Y (k U)
    ∀ N O : VonNeumannAlgebra (couplingSpace q φ v),
    normalClosure Y ≤ N → normalClosure X ≤ O →
    (∀ U, representedBlock (l U) ≤ N.commutant) →
    (∀ U, representedBlock (m U) ≤ O.commutant) →
    (∀ U i a, i ≠ a → ⟪Ω,siteUnit (l U) i a Ω⟫_ℂ = 0) →
    (∀ U i, ⟪Ω,siteUnit (l U) i i Ω⟫_ℂ ≠ 0) →
    ExchangeSide F c (fun U => factorEntropy Ω (representedBlock (l U)) N)
      (spectralSum t) (spectralSum w) →
    ExchangeSide P d (fun U => factorEntropy Ω (representedBlock (m U)) O)
      (spectralSum w) (spectralSum t) →
    (∀ A : Finset (FreeGroup ι),
      factorEntropy Ω (representedBlock (l A)) N + size A * spectralSum w = 0 ∧
      factorEntropy Ω (representedBlock (m A)) O + size A * spectralSum t = 0) ∧
    DenseRange (fun x : N.toStarSubalgebra => x.val Ω) := by
  intro φ Ω X Y l m N O hy hx hN hO hd hdiag hF hP
  have hn : ‖Ω‖ = 1 := by
    have hh : ‖Ω‖^2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re (coupling_unit q φ v)
    nlinarith [norm_nonneg Ω]
  letI : Nontrivial (couplingSpace q φ v) :=
    ⟨⟨Ω,0,fun h => by rw [h,norm_zero] at hn; exact zero_ne_one hn⟩⟩
  have hω (U V E F) : ⟪Ω,l U E (m V F Ω)⟫_ℂ = τ (θ (z.ch U E) * r.ch V Fᵀ) := by
    rw [hz,hr]
    exact (coupling_coefficient q φ v (j U E) (k V Fᵀ)).trans (hq _ _)
  have hm := coupling_marginal_entropies a b μ τ hp hq θ ht Ω hn l m hω
  have he := conjugacy_local_entropy a b μ τ hp hq θ ht u v S T j k hj hk hz hr
  have hvan := exchange_vanishing hrank hF hP hpos w t hw ht' hw1 ht1
    (fun U => (add_comm _ _).le.trans (coupling_defect Ω hn (l U) (represented_block _)
      w (fun i => (hw i).le) hw1 U (hN U) hy (hm U U).1 (he U).1).2.1)
    (fun U => (add_comm _ _).le.trans (coupling_defect Ω hn (m U) (represented_block _)
      t (fun i => (ht' i).le) ht1 U (hO U) hx (hm U U).2 (he U).2).2.1)
  refine ⟨hvan,?_⟩
  exact coupling_cyclicity q φ v S j hj N (fun y => hy (normalClosure_contains Y (op y)))
    hn hN hd hdiag (fun U => (congrArg (factorEntropy Ω (representedBlock (l U)) N + ·) (hm U U).1).trans (hvan U).1)

end
end Entropy
