import Entropy.Matrix.SampleExtension
import Entropy.Matrix.ShiftCovariance

namespace Entropy
open Matrix Finset
noncomputable section
variable {I G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (s : I → I)

omit [Nontrivial T] [Nonempty I] in
theorem label_event_shift (g : G) {A : Finset G} (t : Config A I) :
    S.shift g (labelEvent s S b t) = labelEvent s S b (mapConfig (Equiv.mulLeft g) A t) := by
  let e := Equiv.mulLeft g
  let u := localUnits S.site S.commute (baseHom S b)
  have hm (i : Config A I) : labels s (mapConfig e A i) = mapConfig e A (labels s i) := rfl
  unfold labelEvent
  rw [map_sum]
  apply Fintype.sum_equiv (mapConfig e A)
  intro i
  change S.shift g (if labels s i = t then tensorWord u i i else 0) =
    if labels s (mapConfig e A i) = mapConfig e A t then
      tensorWord u (mapConfig e A i) (mapConfig e A i) else 0
  simp only [hm,(mapConfig e A).injective.eq_iff]
  split
  · exact (tensorWord_shift u e (S.shift g) (fun a x y => (S.shifted g a _).symm) A i i).symm
  · rw [map_zero]

theorem tensor_sampling :
    let a := localUnits S.site S.commute (baseHom S b)
    ∃ Q : Channel T T, (∀ A (i k : Config A I), Q (tensorWord a i k) =
      if i = k then labelEvent s S b i else 0) ∧
      ∀ g x, Q (S.shift g x) = S.shift g (Q x) := by
  intro a
  choose w hw' using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let units := localUnits S.site S.commute (baseHom S b)
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord units i k := hw' A i k
  obtain ⟨Q,hQ⟩ := sample_extension S b s j hj
  have he (A) (i k : Config A I) : Q (tensorWord a i k) =
      if i = k then labelEvent s S b i else 0 := by
    change Q (tensorWord units i k) = _
    rw [← hj,hQ]
    change j A (labelChannel (diagonalPartition (labels s)) (single i k 1)) = _
    rw [label_single]
    split
    · exact label_event_matrix s S b j hj i
    · rw [map_zero]
  refine ⟨Q,he,?_⟩
  intro g
  let σ := homChannel (A := T) (B := T) (S.shift g)
  apply word_channel_unique S b (Q.comp σ) (σ.comp Q)
  intro A i k
  change Q (S.shift g (tensorWord a i k)) = S.shift g (Q (tensorWord a i k))
  rw [← tensorWord_shift a (Equiv.mulLeft g) (S.shift g)
    (fun a x y => (S.shifted g a _).symm),he,he]
  simp only [(mapConfig (Equiv.mulLeft g) A).injective.eq_iff]
  split
  · exact (label_event_shift S b s g i).symm
  · rw [map_zero]

end
end Entropy
