import Entropy.Tree.LocalMirror
import Entropy.Tree.ChartCofinite

namespace Entropy
open Filter
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem localMirror_commute {A : Type} (X Y : A → H →L[ℂ] H) (supp : A → Finset G)
    (T : H →L[ℂ] H) (K : Set G)
    (ht : ∀ a, Disjoint (↑(supp a) : Set G) K →
      Commute T (X a) ∧ Commute T (Y a) ∧ Commute (star T) (X a) ∧ Commute (star T) (Y a))
    (V : Set G) (hd : Disjoint V K) : Commute T (localMirror X Y supp V) := by
  let S := {a | (↑(supp a) : Set G) ⊆ V}
  have h (a) (ha : a ∈ S) := ht a (hd.mono_left ha)
  have h₁ := mirror_invariant X Y S T (fun a ha => (h a ha).1) (fun a ha => (h a ha).2.1)
  have h₂ := mirror_invariant X Y S (star T)
    (fun a ha => (h a ha).2.2.1) (fun a ha => (h a ha).2.2.2)
  apply ContinuousLinearMap.ext
  intro w
  change T ((mirrorSpace X Y S).starProjection w) = (mirrorSpace X Y S).starProjection (T w)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h₁ (Submodule.starProjection_apply_mem _ _)
  intro z hz
  rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero _ _ (h₂ hz)

omit [CompleteSpace H] in
theorem commute_site_of_blocks {V : Set G} {p : Set G → H →L[ℂ] H}
    {Q : G → H →L[ℂ] H} (c : SiteChart V p Q) (B : ℕ → Set G)
    (hb : ∀ j, B j ⊆ V) (hinf : ∀ j, (B j).Infinite)
    (hd : ∀ x, ∀ᶠ j in atTop, x ∉ B j) (y : G) (hy : y ∈ V)
    (K : Set G) (hk : K.Finite) (hout : y ∉ K) (T : H →L[ℂ] H)
    (ht : ∀ A : Set G, Disjoint A K → Commute T (p A)) : Commute T (Q y) := by
  let C := fun j => B j \ K
  have hl := block_limit c hy C (fun j _ h => hb j h.1)
    (fun j => (hinf j).diff hk) (fun x => (hd x).mono fun _ h hx => h hx.1)
  apply ContinuousLinearMap.ext
  intro v
  change T (Q y v) = Q y (T v)
  apply tendsto_nhds_unique ((T.continuous.tendsto _).comp (hl v))
  apply (hl (T v)).congr
  intro j
  have h : Disjoint (insert y (C j)) K := by
    apply Set.disjoint_left.mpr
    rintro x (rfl|hx) h
    · exact hout h
    exact hx.2 h
  exact DFunLike.congr_fun (ht _ h).eq.symm v

end
end Entropy
