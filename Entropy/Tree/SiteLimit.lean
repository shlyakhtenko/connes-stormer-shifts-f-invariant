import Entropy.Tree.SiteBlocks
import Entropy.Tree.ProjectionProducts

namespace Entropy
open Filter
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure SiteChart (V : Set G) (p : Set G → H →L[ℂ] H) (Q : G → H →L[ℂ] H) : Prop where
  symm : ∀ x ∈ V, ∀ u v, ⟪Q x u,v⟫_ℂ = ⟪u,Q x v⟫_ℂ
  idem : ∀ x ∈ V, ∀ v, Q x (Q x v) = Q x v
  commute : ∀ x ∈ V, ∀ y ∈ V, Commute (Q x) (Q y)
  dense : Dense {v : H | ∃ F : Finset G, ∀ x ∈ V, x ∉ F → Q x v = v}
  meetSymm : ∀ A ⊆ V, A.Infinite → ∀ u v, ⟪p A u,v⟫_ℂ = ⟪u,p A v⟫_ℂ
  meetIdem : ∀ A ⊆ V, A.Infinite → ∀ v, p A (p A v) = p A v
  fixed : ∀ A ⊆ V, A.Infinite → ∀ v, p A v = v ↔ ∀ x ∈ A, Q x v = v

variable {V : Set G} {p : Set G → H →L[ℂ] H} {Q : G → H →L[ℂ] H}
  (c : SiteChart V p Q) {y : G} (hy : y ∈ V)
include c hy

theorem block_agreement (B : Set G) (hb : B ⊆ V) (hinf : B.Infinite)
    (v : H) (hv : ∀ x ∈ B, Q x v = v) :
    p (insert y B) v = Q y v := by
  let A := insert y B
  have hA : A ⊆ V := Set.insert_subset hy hb
  have hi : A.Infinite := hinf.mono (Set.subset_insert _ _)
  have h₁ : p A (Q y v) = Q y v := by
    apply (c.fixed A hA hi _).mpr
    rintro x (rfl|hx)
    · exact c.idem _ hy _
    rw [show Q x (Q y v) = Q y (Q x v) from DFunLike.congr_fun
      (c.commute x (hb hx) y hy).eq v,hv x hx]
  apply ext_inner_right ℂ
  intro w
  have h₂ := (c.fixed A hA hi _).mp (c.meetIdem A hA hi w) y (Set.mem_insert _ _)
  change ⟪p A v,w⟫_ℂ = _
  rw [c.meetSymm A hA hi,← h₂,← c.symm y hy,← c.meetSymm A hA hi,h₁]

theorem block_limit (B : ℕ → Set G) (hb : ∀ j, B j ⊆ V) (hinf : ∀ j, (B j).Infinite)
    (hd : ∀ x, ∀ᶠ j in atTop, x ∉ B j) (v : H) :
    Tendsto (fun j => p (insert y (B j)) v) atTop (nhds (Q y v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨w,hw,F,hF⟩ := Metric.dense_iff.mp c.dense v (ε/2) (by positivity)
  rw [Metric.mem_ball,dist_comm] at hw
  filter_upwards [F.eventually_all.mpr (fun x _ => hd x)] with j hj
  have e := block_agreement c hy (B j) (hb j) (hinf j) w
    (fun x hx => hF x (hb j hx) (fun h => hj x h hx))
  let A := insert y (B j)
  have hA : A ⊆ V := Set.insert_subset hy (hb j)
  have hI : A.Infinite := (hinf j).mono (Set.subset_insert _ _)
  have h₁ := (projection_norm_le (p A) (v-w) (c.meetSymm A hA hI) (c.meetIdem A hA hI)).1
  have h₂ := (projection_norm_le (Q y) (v-w) (c.symm y hy) (c.idem y hy)).1
  rw [map_sub,← dist_eq_norm,← dist_eq_norm] at h₁ h₂
  refine (dist_triangle _ (p A w) _).trans_lt ?_
  refine lt_of_lt_of_eq (add_lt_add (h₁.trans_lt hw) ?_) (add_halves ε)
  rw [show p A w = Q y w from e,dist_comm]
  exact h₂.trans_lt hw

end
end Entropy
