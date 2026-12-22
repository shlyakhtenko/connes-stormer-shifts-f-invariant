import Entropy.Matrix.BlockExhaustion

namespace Entropy
open MulOpposite Matrix Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace Kronecker
noncomputable section
set_option maxHeartbeats 1500000
variable {G I J L K : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D M A B : AlgebraData}
  {p : VectorPairing D L} {q : VectorPairing M K} {w : I → ℝ} {t : J → ℝ}
  {z : ChannelFamily D (fun U : Finset G => Config U I)}
  {r : ChannelFamily M (fun U : Finset G => Config U J)}

/-- Lemma 6.1 with the two block representations of the coupling. -/
theorem conjugacy_local_entropy (a : LocalEntropyLaw p w z) (b : LocalEntropyLaw q t r)
    (μ : D → ℂ) (τ : M → ℂ)
    (hp : ∀ x y, p.form x y = μ (x*y)) (hq : ∀ x y, q.form x y = τ (x*y))
    (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ x, τ (θ x) = μ x)
    (u : Channel A D) (v : Channel B M) (S : TensorSystem G A) (T : TensorSystem G B)
    (j : ∀ U, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A)
    (k : ∀ U, Matrix (Config U J) (Config U J) ℂ →⋆ₐ[ℂ] B)
    (hj : ∀ U, (j U).range = (S.incl U).range) (hk : ∀ U, (k U).range = (T.incl U).range)
    (hz : ∀ U E, z.ch U E = u (j U E)) (hr : ∀ U F, r.ch U F = v (k U F))
    (U : Finset G) :
    let φ := transportChannel θ u
    let Ω := couplingVector q φ v
    let X := couplingLeftHom q φ v
    let Y : (oppositeData B).carrier →⋆ₐ[ℂ] (couplingSpace q φ v →L[ℂ] couplingSpace q φ v) :=
      couplingRightHom q φ v
    size U * spectralSum w +
      factorEntropy Ω (representedBlock (X.comp (j U))) (normalClosure Y) = eigenEntropy w U ∧
    size U * spectralSum t +
      factorEntropy Ω (representedBlock (transposedBlock Y (k U))) (normalClosure X) = eigenEntropy t U := by
  intro φ Ω X Y
  let f := fun V => X.comp (j V)
  let g := fun V => transposedBlock Y (k V)
  have hn : ‖Ω‖ = 1 := by
    have hh : ‖Ω‖^2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re (coupling_unit q φ v)
    nlinarith [norm_nonneg Ω]
  letI : Nontrivial (couplingSpace q φ v) :=
    ⟨⟨Ω,0,fun h => by rw [h,norm_zero] at hn; exact zero_ne_one hn⟩⟩
  have hc (x : A) (y : oppositeData B) : Commute (X x) (Y y) :=
    coupled_commute q φ v x (unop y)
  have hm : normalClosure X ≤ (normalClosure Y).commutant := by
    unfold normalClosure
    rw [commutant_commutant]
    intro a ha
    refine (commutant_iff Y _).mpr (fun b => ?_)
    exact mem_commutant_iff.mp ha _ ((commutant_iff X _).mpr (fun a => (hc a b).eq))
  obtain ⟨hX,hX'⟩ := block_exhaustion S j hj X X (by fun_prop) rfl f (fun _ => rfl)
  have hYc : Continuous (fun y : B => Y (op y)) := by
    have h : Continuous Y := by fun_prop
    exact h.comp continuous_op
  obtain ⟨hY,hY'⟩ := block_exhaustion T k hk Y (fun y => Y (op y)) hYc (by
    ext x
    exact ⟨fun ⟨b,hb⟩ => ⟨op b,hb⟩,fun ⟨b,hb⟩ => ⟨unop b,hb⟩⟩) g (by
      intro V
      ext x
      constructor
      · rintro ⟨E,rfl⟩
        exact ⟨Eᵀ,rfl⟩
      · rintro ⟨E,rfl⟩
        refine ⟨Eᵀ,?_⟩
        change Y (op (k V Eᵀᵀ)) = Y (op (k V E))
        rw [transpose_transpose])
  rw [← hY',← hX']
  refine local_coupling_entropy a b μ τ hp hq θ ht Ω hn _ _ hX hY
    (by rw [hX',hY']; exact hm) f g (fun V => represented_block _) (fun V => represented_block _)
    ?_ U
  intro V W E F
  rw [hz,hr]
  exact (coupling_coefficient q φ v (j V E) (k W Fᵀ)).trans (hq _ _)

end
end Entropy
