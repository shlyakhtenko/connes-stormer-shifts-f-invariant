import Entropy.Matrix.OffsetRate
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {G F α : Type} [Group G] [DecidableEq G] [Fintype F] [DecidableEq F]
  {T M : AlgebraData} (S : TensorSystem G T)
  (u : Channel (fullMatrix F) S.base.toAlgebraData)
  [DecidableEq α] (r : F → α)

include r in
theorem word_retracts [Nonempty F] (h : HasBlocks r u) (hs : Function.Surjective u)
    (hd : Fintype.card (PairsOf r) = Module.finrank ℂ S.base) :
    ∃ q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A F),
      ∀ A i j, S.incl A ((q A).project (single i j 1)) =
        tensorWord (localUnits S.site S.commute u) i j := by
  choose v' hv' using block_channel S u
  have sec (A : Finset G) : ∃ f : (S.block A) →⋆ₐ[ℂ] Matrix (Config A F) (Config A F) ℂ,
      ∀ y, v' A (f y) = y := by
    have dim : Fintype.card (PairsOf (labels (U := A) r)) = Module.finrank ℂ (S.block A) := by
      rw [pair_count,hd,S.dimension]
    obtain ⟨f,_,hf⟩ := pinch_section _ (v' A) (block_word_law r S u h (v' A) (hv' A))
      (block_surjective S u (v' A) (hv' A) r h hs) dim
    exact ⟨f,hf⟩
  choose f hf using sec
  let q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A F) :=
    fun A => ⟨v' A,homChannel (f A),hf A⟩
  exact ⟨q,hv'⟩

theorem line_chart_data [Nontrivial M] (φ : Channel T M) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (w : Channel (fullMatrix I) S.base.toAlgebraData)
      (q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I)),
      ∀ A i j, S.incl A ((q A).project (single i j 1)) =
        tensorWord (localUnits S.site S.commute w) i j := by
  obtain ⟨n,d,hd,⟨j⟩⟩ := finite_block_coordinates S.base
  letI : Nonempty (Fin n) := by
    by_contra h
    have hzero : (0 : S.base) = 1 := by
      apply j.symm.injective
      funext i
      exact (h ⟨i⟩).elim
    have he := congrArg (S.site 1) hzero
    rw [map_zero,map_one] at he
    have hf := congrArg φ he
    rw [map_zero,φ.unital] at hf
    exact zero_ne_one hf
  letI (i : Fin n) : NeZero (d i) := hd i
  letI (i : Fin n) : Nonempty (Fin (d i)) := inferInstance
  let I := Σ i, Fin (d i)
  letI : Nonempty I := ⟨⟨Classical.arbitrary _,Classical.arbitrary _⟩⟩
  refine ⟨I,_,_,inferInstance,sumProjection (fun i => Fin (d i)) j,?_⟩
  exact word_retracts S _ Sigma.fst (sum_projection_blocks _ j)
    (sum_projection_onto _ j) ((sum_count _).trans j.toAlgEquiv.toLinearEquiv.finrank_eq)
end
end Entropy
