import Entropy.Matrix.LocalDefect
namespace Entropy
open MeasureTheory MulOpposite Matrix Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace Kronecker
noncomputable section
set_option maxHeartbeats 4200000
variable {G : Type} [Group G] [DecidableEq G] [Countable G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableMul₂ G] [MeasurableInv G]
variable {I J L K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D M A B : AlgebraData}
  {p : VectorPairing D L} {q : VectorPairing M K} {w : I → ℝ} {t : J → ℝ}

theorem enlarged_coupling_cyclicity (law : GaboriauLyonsInput G)
    (f : ℕ → G) (n : ℕ) (hf : f 0 = 1) (hn' : 0 < n)
  {z : ChannelFamily D (fun U : Finset G => Config U I)}
  {r : ChannelFamily M (fun U : Finset G => Config U J)}
    (a : LocalEntropyLaw (G := G) p w z) (b : LocalEntropyLaw (G := G) q t r)
    (μ : D → ℂ) (τ : M → ℂ)
    (hp : ∀ x y, p.form x y = μ (x*y)) (hq : ∀ x y, q.form x y = τ (x*y))
    (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ x, τ (θ x) = μ x)
    (u : Channel A D) (v : Channel B M) (S : TensorSystem G A) (T : TensorSystem G B)
    (j : ∀ U, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A)
    (k : ∀ U, Matrix (Config U J) (Config U J) ℂ →⋆ₐ[ℂ] B)
    (hj : ∀ U, (j U).range = (S.incl U).range) (hk : ∀ U, (k U).range = (T.incl U).range)
    (hz : ∀ U E, z.ch U E = u (j U E)) (hr : ∀ U F, r.ch U F = v (k U F))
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
    (∀ U i a, i ≠ a → ⟪Ω,siteUnit (l U) i a Ω⟫_ℂ = 0) →
    (∀ U i, ⟪Ω,siteUnit (l U) i i Ω⟫_ℂ ≠ 0) →
    let J := fun g => (X.comp (S.site g)).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) bX)
    (∀ g, 1 ≠ g → ∃ y ∈ normalClosure Y, blockFlip (J 1) (J g) Ω = y Ω) →
    ∀ᵐ i ∂law.law, DenseRange (fun a :
      (regionCondition (leftSites S X) (rightSites T Y bY) f n i).toStarSubalgebra => a.val Ω) := by
  intro φ Ω X Y l hd hdiag F hflip
  let m := fun U => transposedBlock Y (k U)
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
  have hx (A : Finset G) : sitesJoin W A = representedBlock (l A) :=
    image_block (left_site_image S X) A (j A) (hj A) (l A) rfl
  have hy (A : Finset G) : sitesJoin V A = representedBlock (m A) :=
    right_block_join T Y bY A (k A) (hk A)
  have hL : sitesJoin W Set.univ = normalClosure X := sites_full S X
  have hM : sitesJoin V Set.univ = normalClosure Y := right_full T Y bY k hk
  have mx (i) : matrixSizeLE (Fintype.card I) (W i) :=
    ⟨I,inferInstance,inferInstance,inferInstance,F i,site_matrix_chart S X bX i,le_rfl⟩
  have my (i) : matrixSizeLE (Fintype.card J) (V i) :=
    ⟨J,inferInstance,inferInstance,inferInstance,_,represented_block
      (transposedBlock Y ((T.site i).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) bY))),le_rfl⟩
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
  have he := conjugacy_local_entropy a b μ τ hp hq θ ht u v S T j k hj hk hz hr
  have hl := local_defect_bound Ω hn W V l hx w (fun A => (hm A A).1) hw hw1
    (fun A => by rw [hM]; exact (he A).1)
  have hr' := local_defect_bound Ω hn V W m hy t (fun A => (hm A A).2) ht' ht1
    (fun A => by rw [hL]; exact (he A).2)
  refine region_cyclicity Ω W V f n hn (left_sites_commute S X) (right_commuting T Y bY)
    cc _ _ h₁ h₂ law hf hn' U hu hU hV _ _ mx my _ _ (by positivity) hl hr' ?_
    (fun A N ha _ h => local_root_orbit Ω hn W l hx w (fun B => (hm B B).1) hd hdiag A N ha h)
    F (site_matrix_chart S X bX) ?_
  · rw [hM,hL]
    apply coupling_orbit_dense q φ v S j hj
    · exact fun b => (le_sup_left : normalClosure Y ≤ normalClosure Y ⊔ normalClosure X)
        (normalClosure_contains (M := oppositeData B) Y (op b))
    exact fun A E => orbit_invariant Ω
      ((le_sup_right : normalClosure X ≤ normalClosure Y ⊔ normalClosure X)
        (normalClosure_contains X (j A E))) (orbit_self Ω _)
  rw [hM]
  exact hflip
end
end Entropy
