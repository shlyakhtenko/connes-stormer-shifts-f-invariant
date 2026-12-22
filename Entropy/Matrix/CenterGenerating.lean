import Entropy.Matrix.SampleExtension
import Entropy.Matrix.LabelCompression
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

theorem center_product_generating {K : Type} [Fintype K] [DecidableEq K] (r : I → K)
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hi : Function.Injective ρ)
    (hn : ∀ u v : H, ∃ w : X, ∀ a : M, ⟪u,ρ a v⟫_ℂ = e.symm a w)
    (hd : DenseRange (fun x => π x ξ))
    (hρ : ∀ a, ρ a ∈ normalClosure π)
    (ω : T →L[ℂ] ℂ) (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (hu : ω 1 = 1)
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (q : I → ℂ)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass q i else 0)
    (s : I → I) (hs : ∀ i, r (s i) = r i)
    (Q : Channel T T)
    (hQ : ∀ A (i k : Config A I),
      Q (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if i = k then labelEvent s S b i else 0)
    (hφ : ∀ x, ρ (φ x) = π (Q x))
    (hcomm : ∀ a A (i k : Config A I), labels r i = labels r k →
      Commute (ρ a) (π (tensorWord (localUnits S.site S.commute (baseHom S b)) i k))) :
    Generating e S α φ := by
  choose w hw' using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let units := localUnits S.site S.commute (baseHom S b)
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord units i k := hw' A i k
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
  have hx (A) := separated_dense units j hj ω q ht hd' hp A
  choose E hE using fun A => label_compression (labels r) π (j A) ξ ρ ω (configMass q) hw
    (fun i k => by rw [hj,hp]) hu (hx A) hρ
  let F := fun A => (homChannel (A := fullMatrix (Config A I))
    (B := (S.block A).toAlgebraData) (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))).comp (E A)
  apply generating_of_local_coefficients e S α φ π ρ ξ he hi hn hd F
  intro U a c d
  obtain ⟨y,rfl⟩ := (w U).surjective c
  obtain ⟨z,rfl⟩ := (w U).surjective d
  rw [hφ]
  obtain ⟨f,hf⟩ := (hE U).2.2 a (fun i k he => by rw [hj]; exact hcomm a U i k he)
  have hQ' (X) : Q (j U X) = j U (sampleDiagonal (labels s) X) := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => simp only [map_add,hx,hy]
    | h_std_basis i k z =>
      have hz : single i k z = z • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hz,map_smul,map_smul,map_smul,map_smul,hj,hQ]
      change _ = z • j U (labelChannel (diagonalPartition (labels s)) (single i k 1))
      rw [label_single]
      split
      · rw [← label_event_matrix s S b j hj]; rfl
      · rw [map_zero]
  have hx' : Q (j U (E U a)) = j U (E U a) := by
    rw [hQ',hf,sample_fixed (labels s) (labels r) (fun i => funext (fun g => hs (i g)))]
  change ⟪π (j U y) ξ,π (Q (j U (E U a))) (π (j U z) ξ)⟫_ℂ = _
  rw [hx']
  exact (hE U).1 a y z

end Entropy
