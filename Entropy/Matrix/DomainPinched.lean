import Entropy.Matrix.DomainConfig
import Entropy.Matrix.CentralizerShift
namespace Entropy
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {G I : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T M : AlgebraData} (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  (φ : Channel T M) (α : G →* (M ≃⋆ₐ[ℂ] M))
  (v : ChannelFamily M (fun A : Finset G => Config A I))

theorem domain_rechart (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hv : ∀ A i j, v.ch A (single i j 1) =
      φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i j)) :
    ∃ y : ChannelFamily M (fun A : Finset G => Config A I),
      (∀ A, y.ch A = v.ch A) ∧ domainConfigCovariant α y := by
  choose w hw using block_channel S (baseHom S b)
  let inc := fun A => (homChannel (A := (S.block A).toAlgebraData) (B := T) (S.incl A)).comp (w A)
  let m := localUnits S.site S.commute (baseHom S b)
  have h (A i j) : inc A (single i j 1) = tensorWord m i j := hw A i j
  refine ⟨tensorFamily m inc h φ,?_,fun _ _ => rfl,fun g =>
    tensorFamily_shift m (Equiv.mulLeft g) (S.shift g) (fun a x y => (S.shifted g a _).symm)
      inc h φ (α g) (he g)⟩
  intro A
  apply channel_ext
  intro X
  change φ (inc A X) = v.ch A X
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,hx,hy]
  | h_std_basis i j z =>
    have hz : single i j z = z • single i j (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,h,hv]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H)
  (y : ChannelFamily (vnData N) (fun A : Finset G => Config A I))

theorem domain_pinched_block (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (q : I → ℝ)
    (hy : ∀ A i j, (y.ch A (single i j 1) : N.toStarSubalgebra).val =
      π (if blockWeight q i = blockWeight q j then
        tensorWord (localUnits S.site S.commute (baseHom S b)) i j else 0)) (A : Finset G) :
    DomainBlock (fun i j => y.ch A (single i j 1)) (fun i => blockWeight q i) := by
  constructor
  · intro i j
    rw [← channel_star,star_eq_conjTranspose,conjTranspose_single,star_one]
  · intro i j hij
    apply Subtype.ext
    rw [hy,if_neg hij,map_zero]
    rfl
  intro i j k l hij hkl
  apply Subtype.ext
  change (y.ch A (single i j 1) : N.toStarSubalgebra).val *
    (y.ch A (single k l 1) : N.toStarSubalgebra).val = _
  rw [hy,hy,if_pos hij,if_pos hkl,← map_mul,word_multiply _ (mapped_units S b)]
  by_cases he : j = k
  · subst k
    rw [if_pos rfl,if_pos rfl,hy,if_pos (hij.trans hkl)]
  rw [if_neg he,if_neg he,map_zero]
  rfl
end
end Entropy
