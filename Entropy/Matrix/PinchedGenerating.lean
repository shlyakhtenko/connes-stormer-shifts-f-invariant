import Entropy.Matrix.LabelGenerating
import Entropy.Matrix.PinchedModel

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
variable {G I K : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] {T : AlgebraData} [Nontrivial T]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  (r : I → K) (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : Channel T T)
  (hP : ∀ A (i k : Config A I),
    P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      tensorWord (labelUnits r S b) i k)

include hP in
theorem pinched_event_commutes (a : H →L[ℂ] H) (ha : a ∈ pinchedClosure π P)
    (A : Finset G) (t : Config A K) : Commute a (π (labelEvent r S b t)) := by
  choose w hw' using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let s := localUnits S.site S.commute (baseHom S b)
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord s i k := hw' A i k
  have hr (A) : (j A).range = (S.incl A).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨w A x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (w A).surjective x
      exact ⟨y,rfl⟩
  have hd' : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  rw [pinchedClosure,VonNeumannAlgebra.mem_commutant_iff] at ha
  symm
  apply ha
  rw [pinched_commutant_iff]
  intro x
  exact ((pinching_commutes_event r S b j hj P hP hd' t x).symm.map π).eq

omit [Nontrivial T] [DecidableEq G] in
theorem pinched_shift_stable (U : G →* (H ≃ₗᵢ[ℂ] H))
    (hu : ∀ g x, (U g).conjStarAlgEquiv (π x) = π (S.shift g x))
    (hs : ∀ g x, P (S.shift g x) = S.shift g (P x))
    (g : G) (a : H →L[ℂ] H) :
    a ∈ pinchedClosure π P ↔ (U g).conjStarAlgEquiv a ∈ pinchedClosure π P := by
  have h (k : G) := pinched_stable π P (S.shift k) (U k) (hu k) (hs k)
  refine ⟨h g a,fun ha => ?_⟩
  have he := h g⁻¹ _ ha
  rw [map_inv] at he
  change (U g).conjStarAlgEquiv.symm ((U g).conjStarAlgEquiv a) ∈ _ at he
  rwa [StarAlgEquiv.symm_apply_apply] at he

include hP in
theorem pinched_generating (U : G →* (H ≃ₗᵢ[ℂ] H))
    (hu : ∀ g x, (U g).conjStarAlgEquiv (π x) = π (S.shift g x))
    (hs : ∀ g x, P (S.shift g x) = S.shift g (P x))
    (ξ : H) (hd : DenseRange (fun x => π x ξ))
    (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (h1 : ω 1 = 1)
    (q : I → ℂ) (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass q i else 0) :
    let N := pinchedClosure π P
    ∃ φ : Channel T (vnData N), (∀ x, (φ x : N.toStarSubalgebra).val = π (P x)) ∧
      Generating (concretePredual N) S (vnAction N U (pinched_shift_stable S π P U hu hs)) φ ∧
      DeterminesNormal (concretePredual N) S φ := by
  intro N
  obtain ⟨φ,hφ⟩ := pinched_channel π P
  refine ⟨φ,hφ,?_⟩
  refine label_product_generating (M := vnData N) (concretePredual N) S _ φ π
    N.toStarSubalgebra.subtype ξ r ?_ Subtype.val_injective (vn_normal N) hd
    (fun a => pinched_le π P _ a.property) ω hw h1 b q hp P hP hφ
    (fun a => pinched_event_commutes S b r π P hP _ a.property)
  intro g x
  apply Subtype.ext
  change (φ (S.shift g x) : N.toStarSubalgebra).val =
    (U g).conjStarAlgEquiv (φ x : N.toStarSubalgebra).val
  rw [hφ,hφ,hu,hs]

end
end Entropy
