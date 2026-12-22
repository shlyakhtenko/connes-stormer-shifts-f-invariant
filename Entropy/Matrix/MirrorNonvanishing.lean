import Entropy.Matrix.CoupledNonvanishing
import Entropy.Matrix.MirrorSwaps

namespace Entropy
open MeasureTheory Filter VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [MeasurableMul₂ G] [MeasurableInv G]
  {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] [SecondCountableTopology L]

variable [DecidableEq G] {I : Type}

def awayFrom (X Y : I → L →L[ℂ] L) (supp : I → Finset G) (K : Set G) (z : L →L[ℂ] L) :=
  ∀ j, Disjoint (↑(supp j) : Set G) K →
    Commute z (X j) ∧ Commute z (Y j) ∧ Commute (star z) (X j) ∧ Commute (star z) (Y j)

theorem mirror_nonvanishing (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (M : VonNeumannAlgebra H) (ξ : H) (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L)
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (x : M.toStarSubalgebra) {t : ℝ} (ht : 0 < t)
    (hx : stateEigen M ξ t x.val) (hne : x.val ξ ≠ 0)
    (W : G → VonNeumannAlgebra L) (X Y : I → L →L[ℂ] L) (supp : I → Finset G)
    (hΩ : ‖Ω‖ = 1)
    (hd : ∀ᵐ i ∂r.law, ∀ n, ∃ N : VonNeumannAlgebra L,
      MirrorSwaps W Ω (enlargement f i (n+1)) N X Y supp ∧
      DenseRange (fun a : (N ⊔ sitesJoin W (enlargement f i (n+1))).toStarSubalgebra => a.val Ω))
    (U : G → L →L[ℂ] L) (hu : ∀ g v, ‖U g v‖ = ‖v‖)
    (hc : ∀ g A v, U g (localMirror X Y supp A v) = localMirror X Y supp ((Equiv.mulLeft g) '' A) (U g v))
    (hs : ∀ g, ∃ u : M.toStarSubalgebra, u.val ∈ unitary (H →L[ℂ] H) ∧
      u.val ∈ stateCentralizer M ξ ∧ U g (π x Ω) = π (u*x*star u) Ω)
    (B : ℕ → VonNeumannAlgebra H) (hb : ∀ n, B n ≤ stateCentralizer M ξ) (hmono : Monotone B)
    (ha : ∀ u ∈ stateCentralizer M ξ, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∃ a ∈ B n, ‖(u-a) ξ‖ < ε)
    (hm : ∀ n, ∀ a : M.toStarSubalgebra, a.val ∈ B n → ‖a.val‖ ≤ 1 →
      ∃ b : L →L[ℂ] L, ‖b‖ ≤ 1 ∧ Commute b (π x) ∧ b Ω = π (star a) Ω ∧
        awayFrom X Y supp (initialSites f n) (π a * b))
    : ∃ K : Finset G, localMirror X Y supp (↑K)ᶜ (π x Ω) ≠ 0 := by
  have hp := localMirror_projection X Y supp
  apply coupled_nonvanishing r e f hf h₀ M ξ π Ω hφ x ht hx hne _ hp U hu hc hs B hb hmono ha
    (fun n => awayFrom X Y supp (initialSites f n)) hm
  filter_upwards [r.injective,hd] with i hi h
  intro n
  obtain ⟨N,hsw,hd'⟩ := h n
  have hb' := fun j => blocks_inside f i h₀ j n
  have hinf := siteBlocks_infinite f i e hi
  have hV := (hinf 0).mono (hb' 0)
  have c := cyclic_site_chart W Ω _ N _ hsw.sites hp
    (mirror_site_motions W Ω _ N X Y supp hsw) hΩ hV hsw.comm hd'
  refine ⟨_,c,?_⟩
  intro y hy k _ hout z hz
  exact commute_site_of_blocks c _ hb' hinf (blocks_escape f i hf) y hy
    (initialSites f k) ((Finset.range k).finite_toSet.image f) hout z
    (localMirror_commute X Y supp z _ hz)

end
end Entropy
