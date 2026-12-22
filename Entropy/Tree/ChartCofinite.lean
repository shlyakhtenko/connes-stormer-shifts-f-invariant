import Entropy.Tree.LocalProjection

namespace Entropy
open Filter
noncomputable section
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem chart_cofinite (e : ℕ ↪ RankTwo) (f : ℕ → G) (hf : Function.Surjective f)
    (h₀ : f 0 = 1) (i : RankTwo → G) (hi : i 1 = 1) (hj : Function.Injective i)
    {p : Set G → H →L[ℂ] H} (hp : LocalProjection p) {Q : G → H →L[ℂ] H}
    (c : ∀ n, SiteChart (enlargement f i (n+1)) p Q)
    (K : Finset G) (v : H) (hv : ∀ a ∉ K, Q a v = v) : p (↑K)ᶜ v = v := by
  apply (hp.local_fixed _ _).mpr
  intro F hF
  have h : ∀ᶠ n in atTop, ∀ x ∈ F, x ∈ enlargement f i (n+1) :=
    F.eventually_all.mpr fun x _ => enlargement_eventually f i hf hi x
  obtain ⟨n,hn⟩ := h.exists
  let A := enlargement f i (n+1) \ ↑K
  have hA : A.Infinite := ((siteBlocks_infinite f i e hj 0).mono
    (blocks_inside f i h₀ 0 n)).diff K.finite_toSet
  apply hp.restrict_fixed (B := A) (fun x hx => ⟨hn x hx,hF hx⟩)
  exact ((c n).fixed A (fun _ hx => hx.1) hA v).mpr fun x hx => hv x hx.2

end
end Entropy
