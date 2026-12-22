import Entropy.Matrix.SpectralExpectation
import Entropy.Matrix.CentralCompression
import Entropy.Matrix.LabelEvents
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

theorem central_product_generating
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hi : Function.Injective ρ)
    (hn : ∀ u v : H, ∃ w : X, ∀ a : M, ⟪u,ρ a v⟫_ℂ = e.symm a w)
    (hd : DenseRange (fun x => π x ξ))
    (hρ : ∀ a, ρ a ∈ normalClosure π)
    (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (hu : ω 1 = 1)
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (q : I → ℝ)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass (fun x => (q x : ℂ)) i else 0)
    (P : Channel T T) (hP : ∀ A (i k : Config A I),
      P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if blockWeight q i = blockWeight q k then
          tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0)
    (hφ : ∀ x, ρ (φ x) = π (P x))
    (hcomm : ∀ a x, ⟪ξ,ρ a (π x ξ)⟫_ℂ = ⟪ξ,π x (ρ a ξ)⟫_ℂ) :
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
  let prob := fun i => (q i : ℂ)
  have hx (A) := separated_dense s j hj ω prob ht hd' hp A
  have hw' (A) (i k : Config A I) : ω (j A (single i k 1)) =
      if i = k then configMass prob i else 0 := by rw [hj,hp]
  choose E hE using fun A => product_compression π ξ (j A) ω (configMass prob) hw ρ
    (hw' A) hu (hx A) hρ
  let F := fun A => (homChannel (A := fullMatrix (Config A I))
    (B := (S.block A).toAlgebraData) (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))).comp (E A)
  apply generating_of_local_coefficients e S α φ π ρ ξ he hi hn hd F
  intro U a c d
  obtain ⟨y,rfl⟩ := (w U).surjective c
  obtain ⟨z,rfl⟩ := (w U).surjective d
  rw [hφ]
  have hv := central_compression_commutes π ξ (j U) ω (configMass prob) hw (hw' U)
    (ρ a) (E U a) (fun Y => hcomm a _) (hE U a)
  have he : diagonal (configMass prob (A := U)) = eigenDensity q U := by
    unfold eigenDensity
    congr 1
    funext i
    simp [productEigenvalue,configMass,prob]
  rw [he] at hv
  have hfix := (spectral_block_iff q U _).mp hv
  have hloc (X : Matrix (Config U I) (Config U I) ℂ) :
      P (j U X) = j U (pinch (eigenLabel q U) X) := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => simp only [map_add,hx,hy]
    | h_std_basis i k t =>
      have ht : single i k t = t • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [ht,map_smul,map_smul,map_smul,map_smul,hj,hP,pinch_single]
      simp only [eigen_label_eq]
      split
      · rw [hj]
      · rw [map_zero]
  have hx' : P (j U (E U a)) = j U (E U a) := by rw [hloc,hfix]
  change ⟪π (j U y) ξ,π (P (j U (E U a))) (π (j U z) ξ)⟫_ℂ = _
  rw [hx']
  exact hE U a y z

end Entropy
