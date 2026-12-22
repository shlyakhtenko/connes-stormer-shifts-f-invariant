import Entropy.Matrix.ProductCompression
import Entropy.Matrix.Separated
import Entropy.Matrix.LocalGeneration
import Entropy.Matrix.FullCoordinates

namespace Entropy
open Matrix
open scoped InnerProductSpace
variable {G I : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T M : AlgebraData} [Nontrivial T]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (S : TensorSystem G T)
  (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)

theorem matrix_product_generating
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hi : Function.Injective ρ)
    (hn : ∀ u v : H, ∃ w : X, ∀ a : M, ⟪u,ρ a v⟫_ℂ = e.symm a w)
    (hd : DenseRange (fun x => π x ξ))
    (hρ : ∀ a, ρ a ∈ normalClosure π)
    (hφ : ∀ x, ρ (φ x) = π x)
    (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (hu : ω 1 = 1)
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (q : I → ℂ)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass q i else 0) :
    Generating e S α φ := by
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
  have ht (A B) (h : A ⊆ B) : (j A).range ≤ (j B).range := by
    rw [hr,hr]
    exact block_inclusion S h
  have hd' : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  have hx (A) := separated_dense s j hj ω q ht hd' hp A
  choose E hE using fun A => product_compression π ξ (j A) ω (configMass q) hw ρ
    (fun i k => by rw [hj,hp]) hu (hx A) hρ
  let F := fun A => (homChannel (A := fullMatrix (Config A I))
    (B := (S.block A).toAlgebraData) (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))).comp (E A)
  apply generating_of_local_coefficients e S α φ π ρ ξ he hi hn hd F
  intro U a c d
  obtain ⟨y,rfl⟩ := (w U).surjective c
  obtain ⟨z,rfl⟩ := (w U).surjective d
  rw [hφ]
  exact hE U a y z

end Entropy
