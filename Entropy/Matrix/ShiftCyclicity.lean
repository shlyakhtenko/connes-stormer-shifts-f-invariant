import Entropy.Matrix.FreeCoupling
import Entropy.Matrix.ChartMarginal
namespace Entropy
open FreeGroup MulOpposite Matrix Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace Kronecker
noncomputable section
set_option maxHeartbeats 4200000
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {I J L K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D M A B : AlgebraData}
  {p : VectorPairing D L} {q : VectorPairing M K} {w : I → ℝ} {t : J → ℝ}

/-- Cyclicity in Proposition 6.2 for invariant pairings with faithful diagonal block marginals. -/
theorem shift_coupling_cyclicity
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
    (bX : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (bY : Matrix J J ℂ ≃⋆ₐ[ℂ] T.base)
    (hi : ∀ g x y, τ (θ (u (S.shift g x)) * v (T.shift g y)) = τ (θ (u x) * v y)) :
    let φ := transportChannel θ u
    let Ω := couplingVector q φ v
    let X := couplingLeftHom q φ v
    let Y : (oppositeData B).carrier →⋆ₐ[ℂ] (couplingSpace q φ v →L[ℂ] couplingSpace q φ v) :=
      couplingRightHom q φ v
    let l := fun U => X.comp (j U)
    let m := fun U => transposedBlock Y (k U)
    let O := vnCenter (normalClosure X ⊔ normalClosure Y) ⊔ normalClosure X
    let N := (normalClosure X ⊔ normalClosure Y).commutant ⊔ normalClosure Y
    (∀ U i a, i ≠ a → ⟪Ω,siteUnit (l U) i a Ω⟫_ℂ = 0) →
    (∀ U i, ⟪Ω,siteUnit (l U) i i Ω⟫_ℂ ≠ 0) →
    (∀ A : Finset (FreeGroup ι),
      factorEntropy Ω (representedBlock (l A)) N + size A * spectralSum w = 0 ∧
      factorEntropy Ω (representedBlock (m A)) O + size A * spectralSum t = 0) ∧
    DenseRange (fun x : N.toStarSubalgebra => x.val Ω) := by
  intro φ Ω X Y l m O N hd hdiag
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
  let W := leftSites S X
  let V := rightSites T Y bY
  have hx (A : Finset (FreeGroup ι)) : sitesJoin W A = representedBlock (l A) :=
    image_block (left_site_image S X) A (j A) (hj A) (l A) rfl
  have hy (A : Finset (FreeGroup ι)) : sitesJoin V A = representedBlock (m A) :=
    right_block_join T Y bY A (k A) (hk A)
  have hL : sitesJoin W Set.univ = normalClosure X := sites_full S X
  have hM : sitesJoin V Set.univ = normalClosure Y := right_full T Y bY k hk
  have mx := site_is_matrix S X bX
  have my (i) : matrixFactor (V i) :=
    ⟨J,inferInstance,inferInstance,inferInstance,_,represented_block
      (transposedBlock Y ((T.site i).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) bY)))⟩
  have cc (i k) : W i ≤ (V k).commutant := by
    intro x h
    apply mem_commutant_iff.mpr
    intro y h'
    obtain ⟨a,rfl⟩ := ((left_site_image S X).local_range i x).mp h
    obtain ⟨c,rfl⟩ := ((right_site_image T Y bY).local_range k y).mp h'
    exact (coupled_commute q φ v (S.site i a) (T.site k c)).symm.eq
  obtain ⟨U,hu,_,hx',hy'⟩ := coupling_shift q φ v S.shift T.shift (by
    intro g x y
    rw [hq,hq]
    exact hi g x y)
  have hU (g) := image_covariance S (left_site_image S X) g (U g) (fun x =>
    ContinuousLinearMap.ext fun t => (hx' g x ((U g).symm t)).trans
      (congrArg (X (S.shift g x)) ((U g).apply_symm_apply t)))
  have hV (g) := image_covariance T (right_site_image T Y bY) g (U g) (fun y =>
    ContinuousLinearMap.ext fun t => (hy' g y ((U g).symm t)).trans
      (congrArg (Y (op (T.shift g y))) ((U g).apply_symm_apply t)))
  have h₁ (A) : siteConditional Ω W A ⊥ = size A * spectralSum w := by
    rw [siteConditional,hx,represented_entropy Ω hn]
    exact (hm A A).1
  have h₂ (A) : siteConditional Ω V A ⊥ = size A * spectralSum t := by
    rw [siteConditional,hy,represented_entropy Ω hn]
    exact (hm A A).2
  have Hs := paired_exchange W V Ω hn mx my (left_sites_commute S X)
    (right_commuting T Y bY) cc (fun g => U g) hu hU hV _ _ h₁ h₂
  simp only [hL,hM] at Hs
  obtain ⟨hF,hP,hpos⟩ := Hs
  have hXY : normalClosure X ≤ (normalClosure Y).commutant := by
    rw [← hL,← hM]
    apply (sitesJoin_le W).mpr
    intro i _
    exact vn_commute_flip ((sitesJoin_le V).mpr (fun k _ => vn_commute_flip (cc i k)))
  have hd' := coupling_conditioning hXY
  have hN (A : Finset (FreeGroup ι)) : representedBlock (l A) ≤ N.commutant :=
    (hx A ▸ sitesJoin_mono W (Set.subset_univ (A : Set (FreeGroup ι))) :
      representedBlock (l A) ≤ sitesJoin W Set.univ).trans (hL.le.trans hd'.1)
  have hO (A : Finset (FreeGroup ι)) : representedBlock (m A) ≤
      (vnCenter (normalClosure X ⊔ normalClosure Y) ⊔ normalClosure X).commutant :=
    (hy A ▸ sitesJoin_mono V (Set.subset_univ (A : Set (FreeGroup ι))) :
      representedBlock (m A) ≤ sitesJoin V Set.univ).trans (hM.le.trans hd'.2)
  simp only [siteConditional,hx,hy] at hF hP
  exact free_coupling_cyclicity a b μ τ hp hq θ ht u v S T j k hj hk hz hr hrank hw ht'
    hw1 ht1 _ _ _ _ hpos N _ le_sup_right le_sup_right hN hO hd hdiag hF hP

end
end Entropy
