import Entropy.Matrix.ModuleVariationalFixed
namespace Entropy
open ClosedSubmodule VonNeumannAlgebra Filter Set Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [Fintype ι] [DecidableEq ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

/-- The entropy inequality in a representation realizing the lift.
Both conditional limits follow from the representation. -/
theorem module_lift_bound (hr : 1 ≤ Fintype.card ι)
    (A : VonNeumannAlgebra H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    {I : D → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (P : ∀ j, LabelPartition (I j) (operatorData H))
    (C : VonNeumannAlgebra H)
    (hp : Monotone (fun j => partitionAlgebra (P j)))
    (hs : sSup (range (fun j => partitionAlgebra (P j))) = C)
    (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ) (t : ℝ) (U : G →* (H ≃ₗᵢ[ℂ] H))
    (hτ : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
    (hn : ∀ z ∈ A.commutant, T ((vectorOrbit A Ω).starProjection * z) = (vecForm Ω z).re)
    (m : ModuleLabelTrace A.commutant C T (vectorOrbit A Ω).starProjection t U)
    (j : H →ₗᵢ[ℂ] K) (Q : ∀ B, LabelPartition (I B) (operatorData K))
    (hq : ∀ B i, projectionAtom (Q B) i (j Ω) = j (projectionAtom (P B) i Ω))
    (W : G → VonNeumannAlgebra K)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (N : VonNeumannAlgebra K)
    (hmono : Monotone (fun B => partitionAlgebra (Q B)))
    (hsup : sSup (range (fun B => partitionAlgebra (Q B))) = N)
    (hmas : N = (N ⊔ sitesJoin W univ).commutant)
    (hi : ∀ x ∈ A, ∃ y ∈ sitesJoin W univ, (∀ a, y (j a) = j (x a)) ∧
      (∀ a, star y (j a) = j (star x a)))
    (he : ∀ y ∈ sitesJoin W univ, ∃ x ∈ A, ∀ a b, ⟪j a,y (j b)⟫_ℂ = ⟪a,x b⟫_ℂ)
    (L : Finset (G ⊕ G) → ℝ) (hl : Submodular L)
    (hinv : ∀ g S, L (S.map (simultaneous g).toEmbedding) = L S)
    (hj : ∀ F B, pairEval L F B = partitionJoint (Q B) (j Ω) W F)
    (h : ℝ) (hm : ∀ F, pairEval L F ∅ = siteConditional (j Ω) W F ⊥)
    (hf : ∀ F, siteConditional (j Ω) W F ⊥ = size F * h) :
    let b := fun B => spectralSum (branchMass (P B) Ω)
    ∃ d, (∀ B, HasLabelEntropy A Ω (P B) (d B)) ∧
      f b - f d = f b + ((((Fintype.card ι : ℝ)-1)*Real.log t : ℝ) : EReal) ∧
      f b - f d ≤ (h : EReal) := by
  intro b
  letI : Countable (FreeGroup ι) := Function.Injective.countable (FreeGroup.toWord_injective (α := ι))
  obtain ⟨d,hd,_,ht,_⟩ := module_dimension_araki A Ω hr P C hp hs T t U hτ hn m
  have hv : ‖j Ω‖ = 1 := (j.norm_map Ω).trans hΩ
  have ha := vn_commute_flip (complementary_commutes W N N hmas)
  have h₁ : Conditional (fun B F => pairEval L F B) (fun F => siteConditional (j Ω) W F N) := by
    intro F
    have ha' := (sitesJoin_mono W (subset_univ (F : Set G))).trans ha
    have hx := partition_conditioning (J := D) (j Ω) hv _ (finite_sites_factor W hw hc F)
      _ hmono N hsup ha'
    refine hx.congr (fun B => ?_)
    simp only [hj,partitionJoint,siteConditional,Finset.coe_empty,sitesJoin_empty,
      factor_empty (j Ω) hv,add_zero,add_sub_cancel_left]
  have h₂ : Conditional (pairEval L) d := by
    intro B
    have hpa : partitionAlgebra (P B) ≤ C := by rw [← hs]; exact le_sSup (mem_range_self B)
    have hqa : partitionAlgebra (Q B) ≤ N := by rw [← hsup]; exact le_sSup (mem_range_self B)
    have hx := module_lift_labels A Ω hΩ (P B) (vn_commute_flip (hpa.trans m.sub)) j (Q B)
      (hq B) _ hi he W hw hc rfl (ha.trans (vn_commute_mono hqa)) (hd B)
    apply hx.congr
    intro F
    rw [hm,hj]
  have hb : (fun B => pairEval L ∅ B) = b := by
    funext B
    simp only [hj,partitionJoint,siteConditional,Finset.coe_empty,sitesJoin_empty,
      factor_empty (j Ω) hv,add_zero,module_lift_mass Ω (P B) j (Q B) (hq B),b]
  have hx := module_variational_exchange (j Ω) hv W hw hc N hmas L hl hinv h₁ d h₂ t h ht
    (fun F => (hm F).trans (hf F))
  refine ⟨d,hd,?_⟩
  rw [← hb]
  exact hx.2
end
end Entropy
