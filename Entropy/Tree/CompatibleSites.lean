import Entropy.Tree.SiteAgreement
import Entropy.Tree.StripReiter

namespace Entropy
open MeasureTheory Filter
noncomputable section
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (f : ℕ → G) (i : RankTwo → G) (e : ℕ ↪ RankTwo)

theorem blocks_inside (hf : f 0 = 1) (j n : ℕ) :
    siteBlocks f i j ⊆ enlargement f i (n+1) := by
  intro x hx
  obtain ⟨t,rfl⟩ := siteBlocks_subset f i j hx
  exact ⟨0,Nat.zero_lt_succ _,t,by rw [hf,mul_one]⟩

theorem enlargement_eventually (hf : Function.Surjective f) (hi : i 1 = 1) (y : G) :
    ∀ᶠ n : ℕ in atTop, y ∈ enlargement f i (n+1) := by
  obtain ⟨n,hn⟩ := enlargement_covers f i hi hf y
  filter_upwards [eventually_ge_atTop n] with m hm
  exact enlargement_mono f i (hm.trans (Nat.le_succ _)) hn

variable {p : Set G → H →L[ℂ] H}

include e in
theorem compatible_sites (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (hi : i 1 = 1) (hj : Function.Injective i)
    (L : ℕ → G → (H →L[ℂ] H) → Prop)
    (h : ∀ n, ∃ Q, SiteChart (enlargement f i (n+1)) p Q ∧
      ∀ y ∈ enlargement f i (n+1), L n y (Q y)) :
    ∃ Q, (∀ n, SiteChart (enlargement f i (n+1)) p Q) ∧
      (∀ n, ∀ y ∈ enlargement f i (n+1), L n y (Q y)) ∧
      (∀ x y, Commute (Q x) (Q y)) ∧
      ∀ (y : G) (v : H), Tendsto (fun j => p (insert y (siteBlocks f i j)) v)
        atTop (nhds (Q y v)) := by
  choose D c hD using h
  obtain ⟨Q,hQ,cQ⟩ := glue_charts c (fun y => (enlargement_eventually f i hf hi y).exists)
    (siteBlocks f i) (blocks_inside f i h₀)
    (siteBlocks_infinite f i e hj) (blocks_escape f i hf)
  refine ⟨Q,cQ,fun n y hy => by rw [hQ n y hy]; exact hD n y hy,?_,?_⟩
  · intro x y
    obtain ⟨n,hx,hy⟩ := ((enlargement_eventually f i hf hi x).and
      (enlargement_eventually f i hf hi y)).exists
    exact (cQ n).commute x hx y hy
  intro y v
  obtain ⟨n,hy⟩ := (enlargement_eventually f i hf hi y).exists
  exact block_limit (cQ n) hy _ (fun j => blocks_inside f i h₀ j n)
    (siteBlocks_infinite f i e hj) (blocks_escape f i hf) v

include e in
theorem reroot_site (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (hi : i 1 = 1) (hj : Function.Injective i) (s : RankTwo)
    {Q D : G → H →L[ℂ] H}
    (c : ∀ n, SiteChart (enlargement f i (n+1)) p Q)
    (d : ∀ n, SiteChart (enlargement f (rerootMap s i) (n+1)) p D)
    (U : H → H) (hu : Continuous U)
    (hp : ∀ A : Set G, ∀ v, U (p A v) = p ((Equiv.mulLeft (i s)⁻¹) '' A) (U v))
    (a : G) (v : H) : U (Q (i s * a) v) = D a (U v) := by
  obtain ⟨n,hn⟩ := (enlargement_eventually f i hf hi (i s*a)).exists
  have h := chart_transport (c n) (d n) hn _ (fun j => blocks_inside f i h₀ j n)
    (siteBlocks_infinite f i e hj) (blocks_escape f i hf) (Equiv.mulLeft (i s)⁻¹)
    (fun x hx => (reroot_enlargement f i s _ x).mpr hx) U hu hp v
  simpa using h

end
end Entropy
