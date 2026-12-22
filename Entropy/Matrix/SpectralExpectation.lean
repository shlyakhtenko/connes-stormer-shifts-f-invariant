import Entropy.Matrix.SpectralPair
import Entropy.Matrix.ShiftCovariance
import Entropy.Matrix.TensorPinching

namespace Entropy
open Matrix Finset
noncomputable section
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]
  (q : I → ℝ) (hq : ∀ i, q i ≠ 0)

omit [DecidableEq I] [Nonempty I] in
theorem eigen_label_eq {A : Finset G} (i k : Config A I) :
    eigenLabel q A i = eigenLabel q A k ↔ blockWeight q i = blockWeight q k := Subtype.ext_iff

include hq in
omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem equal_weight_enlarge {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C)
    (i k : Config A I) (t : Config B I) :
    blockWeight q (mergeConfig h e (i,t)) = blockWeight q (mergeConfig h e (k,t)) ↔
      blockWeight q i = blockWeight q k := by
  rw [← Complex.ofReal_inj,blockWeight_split,blockWeight_split]
  exact ⟨fun h => Complex.ofReal_injective (mul_right_cancel₀
    (show (blockWeight q t : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (blockWeight_ne q hq t)) h),
    fun h => by rw [h]⟩

variable [Group G] {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

include hq in
theorem spectral_expectation :
    let s := localUnits S.site S.commute (baseHom S b)
    ∃ P : Channel T T,
      (∀ A (i k : Config A I), P (tensorWord s i k) =
        if blockWeight q i = blockWeight q k then tensorWord s i k else 0) ∧
      (∀ x, P (P x) = P x) ∧ ∀ g x, P (S.shift g x) = S.shift g (P x) := by
  intro s
  choose w hw using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord s i k := hw A i k
  let v := fun A => (homChannel (A := fullMatrix (Config A I)) (B := T) (j A)).comp
    (labelPinching (eigenLabel q A))
  have hv (A) (i k : Config A I) : v A (single i k 1) =
      if blockWeight q i = blockWeight q k then j A (single i k 1) else 0 := by
    change j A (pinch (eigenLabel q A) (single i k 1)) = _
    rw [pinch_single]
    simp only [eigen_label_eq]
    split <;> simp
  have hc {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C) (i k : Config A I) :
      ∑ t : Config B I, v C (single (mergeConfig h e (i,t)) (mergeConfig h e (k,t)) 1) =
        v A (single i k 1) := by
    simp only [hv,equal_weight_enlarge q hq h e]
    by_cases hi : blockWeight q i = blockWeight q k
    · simp only [if_pos hi,← map_sum]
      exact enlarge_single s j hj h e i k 1
    · simp [hi]
  obtain ⟨P,hP⟩ := word_channel_extension S b v hc
  have he (A) (i k : Config A I) : P (tensorWord s i k) =
      if blockWeight q i = blockWeight q k then tensorWord s i k else 0 := by
    rw [hP,hv,hj]
  refine ⟨P,he,?_,?_⟩
  · apply word_channel_unique S b (P.comp P) P
    intro A i k
    rw [channel_comp_apply,he]
    split
    · rw [he,if_pos (by assumption)]
    · rw [map_zero]
  · intro g
    let σ := homChannel (A := T) (B := T) (S.shift g)
    apply word_channel_unique S b (P.comp σ) (σ.comp P)
    intro A i k
    change P (S.shift g (tensorWord s i k)) = S.shift g (P (tensorWord s i k))
    rw [← tensorWord_shift s (Equiv.mulLeft g) (S.shift g)
      (fun a x y => (S.shifted g a _).symm),he,he,blockWeight_map,blockWeight_map]
    split
    · exact tensorWord_shift s (Equiv.mulLeft g) (S.shift g)
        (fun a x y => (S.shifted g a _).symm) A i k
    · rw [map_zero]

end
end Entropy
