import Entropy.Matrix.StandardCoupling
import Entropy.Matrix.LocalTests
import Entropy.Tree.SiteField
namespace Entropy
open MeasureTheory VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {G : Type} [Group G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

theorem mirror_site_field (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (W : G → VonNeumannAlgebra H) (Ω : H) (X Y : I → H →L[ℂ] H) (supp : I → Finset G)
    (hΩ : ‖Ω‖ = 1)
    (hd : ∀ᵐ i ∂r.law, ∀ n, ∃ N : VonNeumannAlgebra H,
      MirrorSwaps W Ω (enlargement f i (n+1)) N X Y supp ∧
      DenseRange (fun a : (N ⊔ sitesJoin W (enlargement f i (n+1))).toStarSubalgebra => a.val Ω)) :
    ∃ Q : (RankTwo → G) → G → H →L[ℂ] H,
      (∀ i x y, Commute (Q i x) (Q i y)) ∧
      (∀ a (v : (RankTwo → G) → H), Measurable v → Measurable (fun i => Q i a (v i))) ∧
      ∀ᵐ i ∂r.law, (∀ n, SiteChart (enlargement f i (n+1)) (localMirror X Y supp) (Q i)) ∧
        (∀ n, ∀ y ∈ enlargement f i (n+1), Q i y =
          vacantProjection (enlargement f i (n+1)) (localMirror X Y supp) y) ∧
        ∀ y (K : Finset G), y ∉ K → ∀ z, awayFrom X Y supp K z → Commute z (Q i y) := by
  have hp := localMirror_projection X Y supp
  let L := fun (_ : ℕ) (y : G) (P : H →L[ℂ] H) =>
    ∀ K : Finset G, y ∉ K → ∀ z, awayFrom X Y supp K z → Commute z P
  have h : ∀ᵐ i ∂r.law, ∀ n, ∃ Q, SiteChart (enlargement f i (n+1)) (localMirror X Y supp) Q ∧
      ∀ y ∈ enlargement f i (n+1), L n y (Q y) := by
    filter_upwards [r.injective,hd] with i hi h
    intro n
    obtain ⟨N,hsw,hd'⟩ := h n
    have hb := fun j => blocks_inside f i h₀ j n
    have hinf := siteBlocks_infinite f i e hi
    have c := cyclic_site_chart W Ω _ N _ hsw.sites hp
      (mirror_site_motions W Ω _ N X Y supp hsw) hΩ ((hinf 0).mono (hb 0)) hsw.comm hd'
    refine ⟨_,c,?_⟩
    intro y hy K hout z hz
    exact commute_site_of_blocks c _ hb hinf (blocks_escape f i hf) y hy
      K K.finite_toSet hout z (localMirror_commute X Y supp z _ hz)
  obtain ⟨Q,hc,hm,hs⟩ := site_field r f hf h₀ e _ (hp.measurable f hf) L h
  refine ⟨Q,hc,hm,?_⟩
  filter_upwards [r.rooted,r.injective,hs,hd] with i hi hj hq h'
  refine ⟨hq.1,?_,fun y => ?_⟩
  · intro n y hy
    obtain ⟨N,hsw,hd'⟩ := h' n
    have hb := fun j => blocks_inside f i h₀ j n
    have hinf := siteBlocks_infinite f i e hj
    have c := cyclic_site_chart W Ω _ N _ hsw.sites hp
      (mirror_site_motions W Ω _ N X Y supp hsw) hΩ ((hinf 0).mono (hb 0)) hsw.comm hd'
    exact chart_agreement (hq.1 n) c hy hy _ (fun j => Set.subset_inter (hb j) (hb j))
      hinf (blocks_escape f i hf)
  obtain ⟨n,hy⟩ := (enlargement_eventually f i hf hi y).exists
  exact hq.2 n y hy
end
end Entropy
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {G H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (M : VonNeumannAlgebra H) (ξ : H) (D : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer D η).toStarSubalgebra)
  (W : G → VonNeumannAlgebra K)

variable (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
  (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)

theorem both_tests_away (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    (hc : ∀ x y, Commute (π x) (ρ y))
    (hm : ∀ x y, ρ (x*y) = ρ y * ρ x) (ht : ∀ x, ρ (star x) = star (ρ x))
    (a : (stateCentralizer M ξ).toStarSubalgebra) {A : Set G} (ha : (θ a).val ∈ sitesJoin W A) :
    awayFrom (testLeft M ξ D η θ W π) (testRight M ξ D η θ W ρ) LocalTest.support A
      (π (centralElement M ξ a)) ∧
    awayFrom (testLeft M ξ D η θ W π) (testRight M ξ D η θ W ρ) LocalTest.support A
      (ρ (θ a)) := by
  unfold awayFrom
  rw [← forall_and]
  intro j
  rw [← forall_and]
  intro hd
  obtain ⟨h,k⟩ := test_commutes M ξ D η θ W hs a ha j hd
  have hl (b : (stateCentralizer M ξ).toStarSubalgebra) (hb : Commute b j.elem) :
      Commute (π (centralElement M ξ b)) (testLeft M ξ D η θ W π j) :=
    Commute.map (show Commute (centralElement M ξ b) (centralElement M ξ j.elem) from
      Subtype.ext (congrArg (fun t : (stateCentralizer M ξ).toStarSubalgebra => t.val) hb.eq)) π
  have hr (b : (stateCentralizer M ξ).toStarSubalgebra) (hb : Commute b j.elem) :
      Commute (ρ (θ b)) (testRight M ξ D η θ W ρ j) := by
    have e := congrArg ρ (hb.map θ).eq
    rw [hm,hm] at e
    exact e.symm
  rw [← map_star,← ht,← map_star]
  exact ⟨⟨hl a h,hc _ _,hl _ k,hc _ _⟩,
    ⟨(hc _ _).symm,hr a h,(hc _ _).symm,hr _ k⟩⟩
end
end Entropy

namespace Entropy
open MeasureTheory MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure π)) K)
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L)) {Ω : L}
  (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω)

variable {I G : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)


variable [Nonempty I] [Nontrivial T]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
    (stateCentralizer (normalClosure π) m.ξ).toStarSubalgebra)
  (X : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))

variable [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace L] [BorelSpace L]

theorem coupling_site_field (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo)
    (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range)
    (t : I → I → ℝ) (he : ∀ x i k, stateEigen (normalClosure π) m.ξ (t i k)
      (π (S.site x (b (Matrix.single i k 1)))))
    (ω : T →L[ℂ] ℂ) (q : I → ℂ)
    (hω : ∀ a, ⟪m.ξ,π a m.ξ⟫_ℂ = ω a)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if i = k then configMass q i else 0)
    (hΩ : ‖Ω‖ = 1) (hc : ∀ x y, Commute (X x) (Z.act y))
    (hv : ∀ a, X (centralElement M ξ a) Ω = rightCentral π m Y Z (θ a) Ω)
    (B : VonNeumannAlgebra L) (hx : ∀ a, X a ∈ B)
    (hd : ∀ᵐ i ∂r.law, ∀ n : ℕ,
      let R := sitesJoin (rightSites S Y b) (enlargement f i (n+1))
      DenseRange (fun a : ((B ⊔ R).commutant ⊔ R).toStarSubalgebra => a.val Ω)) :
    let W := leftSites S π
    let A := testLeft M ξ _ _ θ W X
    let D := testRight M ξ _ _ θ W (rightCentral π m Y Z)
    ∃ Q : (RankTwo → G) → G → L →L[ℂ] L,
      (∀ i x y, Commute (Q i x) (Q i y)) ∧
      (∀ a (v : (RankTwo → G) → L), Measurable v → Measurable (fun i => Q i a (v i))) ∧
      ∀ᵐ i ∂r.law, (∀ n, SiteChart (enlargement f i (n+1))
        (localMirror A D LocalTest.support) (Q i)) ∧
      (∀ n, ∀ y ∈ enlargement f i (n+1), Q i y = vacantProjection (enlargement f i (n+1))
        (localMirror A D LocalTest.support) y) ∧
      ∀ y (K : Finset G), y ∉ K → ∀ a, (θ a).val ∈ sitesJoin W K →
        Commute (X (centralElement M ξ a)) (Q i y) ∧ Commute (rightCentral π m Y Z (θ a)) (Q i y) := by
  intro W A D
  have h := mirror_site_field r e f hf h₀ (rightSites S Y b) Ω A D LocalTest.support hΩ (by
    filter_upwards [hd] with i hi
    intro n
    let V := enlargement f i (n+1)
    let R := sitesJoin (rightSites S Y b) V
    let N := (B ⊔ R).commutant
    refine ⟨N,concrete_swaps π m Y Z S b M ξ θ X V N j hj t he ω q hω hp
      (vn_commute_mono le_sup_right) ?_ ?_ hv,hi n⟩
    · intro a
      apply commute_sites
      intro x _
      apply mem_commutant_iff.mpr
      intro z hz
      obtain ⟨u,rfl⟩ := ((right_site_image S Y b).local_range x z).mp hz
      rw [← Z.local_eq]
      exact (hc a _).symm.eq
    intro a
    unfold N
    rw [commutant_commutant]
    exact (show B ≤ B ⊔ R from le_sup_left) (hx a))
  obtain ⟨Q,h₁,h₂,h₃⟩ := h
  refine ⟨Q,h₁,h₂,?_⟩
  filter_upwards [h₃] with i hi
  refine ⟨hi.1,hi.2.1,?_⟩
  intro y K hy a ha
  have haway := both_tests_away M ξ _ _ θ W X (rightCentral π m Y Z) (left_sites_commute S π)
    (fun x y => hc x (oppositeElement π m (centralElement _ _ y)))
    (fun x y => normalRight_mul π m Y Z (centralElement _ _ x) (centralElement _ _ y))
    (fun x => normalRight_star π m Y Z (centralElement _ _ x)) a ha
  exact ⟨hi.2.2 y K hy _ haway.1,hi.2.2 y K hy _ haway.2⟩
end
end Entropy
