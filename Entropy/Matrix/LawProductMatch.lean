import Entropy.Matrix.JointCovariance
import Entropy.Matrix.JointSeparable
import Entropy.Matrix.ProjectedProductMatch
import Entropy.Matrix.DetectLocalEigen
import Entropy.Matrix.ProductReiter
import Entropy.Matrix.FreeLifting
import Entropy.Tree.ConeDrift
namespace Entropy
open MeasureTheory Filter Matrix VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Group G] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (S : TensorSystem G (infiniteMatrixAlgebra G I))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

variable [Infinite G] [Countable G] {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (η : Measure J) [IsProbabilityMeasure η]
  (R : TensorSystem G (infiniteMatrixAlgebra G J))
  (c : Matrix J J ℂ ≃⋆ₐ[ℂ] R.base)

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSingletonClass G]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [MeasurableSpace RankTwo] [MeasurableSingletonClass RankTwo]

theorem law_product_match (r : GaboriauLyonsInput G) (e : ℕ ↪ RankTwo) (hη : ∀ i, 0 < η.real {i})
    (hc : ∀ g x, (R.site g (c x) : siteClosure (T := waveAlgebra (G → J)) waveSite).val =
        waveSite g x) (f : ℕ → G) (hf : Function.Surjective f) (h₀ : f 0 = 1) (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) :
    let p := matrixProductState ν G
    let T := infiniteMatrixAlgebra G I
    let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
    let ξ := cyclicVector p
    ∀ (U : G → p.GNS ≃ₗᵢ[ℂ] p.GNS) (_ : ∀ g, U g ξ = ξ)
      (_ : ∀ g a, (U g).conjStarAlgEquiv (π a) = π (S.shift g a))
      (_ : ∀ g a, a ∈ normalClosure π ↔ (U g).conjStarAlgEquiv a ∈ normalClosure π)
      (ρ : T →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L) (X : NormalRealization π ρ ξ Ω)
      (W : G → L ≃ₗᵢ[ℂ] L) (_ : ∀ g, W g Ω = Ω)
      (_ : ∀ g a v, W g (ρ a v) = ρ (S.shift g a) (W g v)), ‖Ω‖ = 1 →
    let q := matrixProductState η G
    let B := infiniteMatrixAlgebra G J
    let δ : B →⋆ₐ[ℂ] (q.GNS →L[ℂ] q.GNS) := q.gnsStarAlgHom
    ∀ (m : ModularModel (vnData (normalClosure δ)) q.GNS)
      (_ : m.ξ = cyclicVector q)
      (θ : (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra)
      (Y : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
      (Z : NormalRealization (oppositeChart m δ) Y m.ξ Ω),
    let σ := rightCentral δ m Y Z
    (∀ a y, Commute (X.act a) (Z.act y)) →
    (∀ a, X.act (centralElement (normalClosure π) ξ a) Ω = σ (θ a) Ω) →
    (∀ a, vecForm m.ξ (θ a).val = vecForm ξ a.val) →
    (∀ n : ℕ, ∀ᵐ i ∂r.law, let N := sitesJoin (rightSites R Y c) (enlargement f i (n+1))
      DenseRange (fun a : ((normalClosure ρ ⊔ N).commutant ⊔ N).toStarSubalgebra => a.val Ω)) →
    ∀ (α : G → (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
        (stateCentralizer (normalClosure π) ξ).toStarSubalgebra)
      (V : G → q.GNS ≃ₗᵢ[ℂ] q.GNS),
      (∀ g a, (V g).conjStarAlgEquiv (δ a) = δ (R.shift g a)) →
      (∀ g a, (θ (α g a)).val = (V g).conjStarAlgEquiv (θ a).val) →
      (∀ g, V g m.ξ = m.ξ) →
      (∀ g a, (α g a).val = (U g).conjStarAlgEquiv a.val) →
      (∀ g b v, W g (Y (MulOpposite.op b) v) = Y (MulOpposite.op (R.shift g b)) (W g v)) →
    Dense (Submodule.span ℂ {z | ∃ a, ∃ b, Y b (ρ a Ω) = z} : Set L) →
    ∀ t : ℝ, ∀ x, t ≠ 0 → stateEigen (normalClosure π) ξ t x → x ≠ 0 →
      matchedCorner (normalClosure π) ξ (normalClosure δ) m.ξ θ t := by
  intro p T π ξ U hu hu' hn ρ Ω X W hw hwρ hΩ q B δ m hm θ Y Z σ hcomm hv hθ hd
    α V hV hα hV' hU hy hjoint t x ht hx hne
  obtain ⟨hsep,_,j,hr,_,he⟩ := shift_word_charts ν G hν S b hb
  have hnx : x ξ ≠ 0 := fun h => hne (hsep x hx.1 h)
  letI : Nontrivial p.GNS := ⟨x ξ,0,hnx⟩
  have hden : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T.carrier))
    simp_rw [hr]
    exact S.dense
  obtain ⟨A,i,k,et,hne'⟩ := detect_local_eigen π ξ (rootMass ν) j hden (cyclic_dense p) he hx hnx
  let y := normalInclusion π (j A (single i k 1))
  have hey : stateEigen (normalClosure π) ξ t y.val := by rw [et]; exact he A i k
  have ht' : 0 < t := lt_of_le_of_ne (et.symm ▸ sq_nonneg _) ht.symm
  have ha : y.val ∈ sitesJoin (leftSites S π) A := by
    rw [image_block (left_site_image S π) A (j A) (hr A) (π.comp (j A)) rfl,represented_block]
    exact ⟨_,rfl⟩
  have hcov (g) (a) (v : L) := joint_covariance π δ m θ X Y Z (cyclic_dense p)
    (by rw [hm]; exact cyclic_dense q) hcomm hjoint (U g) (V g) (W g) (S.shift g) (R.shift g)
    (hu g) (hV' g) (hw g) (hu' g) (hV g) (hwρ g) (hy g) a (α g a) (hU g a).symm (hα g a).symm v
  have hp : ∃ F : Finset G, mirrorProjection (fun a => X.act (centralElement _ ξ a))
      (fun a => σ (θ a)) {a | (θ a).val ∈ sitesJoin (leftSites R δ) (↑F)ᶜ} (X.act y Ω) ≠ 0 := by
    by_contra! hz
    obtain ⟨μ,hμ,h⟩ := product_reiter ν S b η R c r e hη hc f hf h₀ hν hb A U hu hu' hn ρ Ω X W
      hw hwρ y ha t ht' hey hne' hΩ m hm θ Y Z hcomm hv hθ hd α V hV hα
      (fun g a v => (hcov g a v).1) (fun g a v => (hcov g a v).2) hjoint hz
    letI := hμ
    exact no_rank_two_reiter μ h
  obtain ⟨F,hF⟩ := hp
  obtain ⟨_,ho,j',hr',_,he'⟩ := shift_word_charts η G hη R c hc
  refine projected_product_match R π δ ρ Y c ξ m θ hθ Ω X Z hcomm hv ?_ hsep ?_
    (by rw [hm]; exact ho) j' hr' ?_ hey ht F hF
  · intro z
    apply closure_mono _ (cyclic_dense p z)
    rintro _ ⟨a,rfl⟩
    exact ⟨normalInclusion π a,rfl⟩
  · intro a ha ha'
    exact matrix_centralizer_irreducible ν G hν a ((stateCentralizer_iff _ _ _).mp ha).1
      (fun d hd' => (mem_commutant_iff.mp ha' d hd').symm)
  intro D i k
  rw [hm]
  exact ⟨_,he' D i k⟩
end
end Entropy
