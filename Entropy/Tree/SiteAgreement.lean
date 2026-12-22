import Entropy.Tree.SiteLimit

namespace Entropy
open Filter
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {p : Set G → H →L[ℂ] H}

theorem chart_agreement {V W : Set G} {Q D : G → H →L[ℂ] H}
    (c : SiteChart V p Q) (d : SiteChart W p D) {y : G} (hv : y ∈ V) (hw : y ∈ W)
    (B : ℕ → Set G) (hb : ∀ j, B j ⊆ V ∩ W) (hinf : ∀ j, (B j).Infinite)
    (hd : ∀ x, ∀ᶠ j in atTop, x ∉ B j) : Q y = D y := by
  apply ContinuousLinearMap.ext
  intro v
  exact tendsto_nhds_unique (block_limit c hv B (fun j x hx => (hb j hx).1) hinf hd v)
    (block_limit d hw B (fun j x hx => (hb j hx).2) hinf hd v)

theorem chart_transport {V W : Set G} {Q D : G → H →L[ℂ] H}
    (c : SiteChart V p Q) (d : SiteChart W p D) {y : G} (hv : y ∈ V)
    (B : ℕ → Set G) (hb : ∀ j, B j ⊆ V) (hinf : ∀ j, (B j).Infinite)
    (hd : ∀ x, ∀ᶠ j in atTop, x ∉ B j)
    (e : G ≃ G) (he : ∀ x ∈ V, e x ∈ W)
    (U : H → H) (hu : Continuous U)
    (hp : ∀ A : Set G, ∀ v, U (p A v) = p (e '' A) (U v)) (v : H) :
    U (Q y v) = D (e y) (U v) := by
  have h₁ := (hu.tendsto _).comp (block_limit c hv B hb hinf hd v)
  have h₂ := block_limit d (he y hv) (fun j => e '' B j)
    (by rintro j _ ⟨x,hx,rfl⟩; exact he x (hb j hx))
    (fun j => (hinf j).image e.injective.injOn)
    (by
      intro x
      filter_upwards [hd (e.symm x)] with j hj
      rintro ⟨z,hz,rfl⟩
      exact hj (by simpa using hz)) (U v)
  apply tendsto_nhds_unique h₁
  apply h₂.congr
  intro j
  simp [hp,Set.image_insert_eq]

theorem glue_charts {V : ℕ → Set G} {Q : ℕ → G → H →L[ℂ] H}
    (c : ∀ n, SiteChart (V n) p (Q n)) (cover : ∀ y, ∃ n, y ∈ V n)
    (B : ℕ → Set G) (hb : ∀ j n, B j ⊆ V n) (hinf : ∀ j, (B j).Infinite)
    (hd : ∀ x, ∀ᶠ j in atTop, x ∉ B j) :
    ∃ D : G → H →L[ℂ] H, (∀ n y, y ∈ V n → D y = Q n y) ∧
      ∀ n, SiteChart (V n) p D := by
  choose k hk using cover
  let D := fun y => Q (k y) y
  have he (n y) (hy : y ∈ V n) : D y = Q n y :=
    chart_agreement (c (k y)) (c n) (hk y) hy B
      (fun j x hx => ⟨hb j _ hx,hb j _ hx⟩) hinf hd
  refine ⟨D,he,fun n => ?_⟩
  refine ⟨?_,?_,?_,?_,(c n).meetSymm,(c n).meetIdem,?_⟩
  · intro x hx
    rw [he n x hx]
    exact (c n).symm x hx
  · intro x hx
    rw [he n x hx]
    exact (c n).idem x hx
  · intro x hx y hy
    rw [he n x hx,he n y hy]
    exact (c n).commute x hx y hy
  · apply (c n).dense.mono
    rintro v ⟨F,hF⟩
    exact ⟨F,fun x hx h => by rw [he n x hx,hF x hx h]⟩
  intro A hA hI v
  rw [(c n).fixed A hA hI]
  exact forall_congr' fun x => forall_congr' fun hx => by rw [he n x (hA hx)]

end
end Entropy
