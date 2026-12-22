import Entropy.Matrix.DiagonalApproximation

namespace Entropy
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : AlgebraData} {G I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)

def localDiagonalVectors : Set H :=
  {v | ∃ (A : Finset G) (c : Config A I → ℂ), π (j A (diagonal c)) ξ = v}

theorem local_diagonal_dense (hd : Dense (⋃ A, Set.range (j A)))
    (hg : DenseRange (fun x => π x ξ))
    (hp : ∀ A i, π (j A (single i i 1)) ∈ stateCentralizer (normalClosure π) ξ)
    (a : H →L[ℂ] H) (ha : a ∈ normalClosure π)
    (hc : ∀ A i, Commute a (π (j A (single i i 1)))) :
    a ξ ∈ closure (localDiagonalVectors π ξ j) := by
  have hπ : Continuous π := by fun_prop
  have hr := hg.comp hd.denseRange_val (by fun_prop)
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨⟨x,hx⟩,he⟩ := hr.exists_dist_lt (a ξ) hε
  obtain ⟨A,⟨X,rfl⟩⟩ := Set.mem_iUnion.mp hx
  refine ⟨_,⟨A,diag X,rfl⟩,?_⟩
  rw [dist_eq_norm] at he ⊢
  exact lt_of_le_of_lt (diagonal_best (π.comp (j A)) ξ (normalClosure π)
    (fun Y => (normalInclusion π _).property) (hp A) a ha (hc A) X) he

theorem diagonal_sum {K : Type} [Fintype K] [DecidableEq K]
    (f : Matrix K K ℂ →⋆ₐ[ℂ] T) (c : K → ℂ) :
    f (diagonal c) = ∑ i, c i • f (single i i 1) := by
  rw [← sum_single_eq_diagonal,map_sum]
  apply sum_congr rfl
  intro i _
  rw [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

theorem diagonal_commutation
    (m : ModularModel (vnData (normalClosure π)) H) (hm : m.ξ = ξ)
    (hact : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (hg : DenseRange (fun x => π x ξ))
    (b : H →L[ℂ] H) (hb : b ∈ stateCentralizer (normalClosure π) ξ)
    (hc : ∀ A i, Commute b (π (j A (single i i 1))))
    (a : H →L[ℂ] H) (ha : a ∈ normalClosure π)
    (hd : a ξ ∈ closure (localDiagonalVectors π ξ j)) : Commute a b := by
  let N := normalClosure π
  obtain ⟨hb',ht⟩ := (stateCentralizer_iff N ξ b).mp hb
  apply sub_eq_zero.mp
  refine cyclic_separates π ξ m hm hact hg _
    (N.sub_mem (N.mul_mem ha hb') (N.mul_mem hb' ha)) ?_
  rw [ContinuousLinearMap.sub_apply,sub_eq_zero]
  apply ext_inner_left ℂ
  intro v
  refine hg.induction_on (p := fun v => ⟪v,(a*b) ξ⟫_ℂ = ⟪v,(b*a) ξ⟫_ℂ) v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  let z := star (π x)
  have hz : z ∈ N := N.toStarSubalgebra.star_mem' (normalInclusion π x).property
  have h (y : H →L[ℂ] H) (hy : y ∈ N) :
      ⟪π x ξ,(y*b) ξ⟫_ℂ = ⟪ξ,b (z (y ξ))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply,← mul_assoc]
    exact (ht _ (N.mul_mem hz hy)).symm
  have he : ⟪ξ,b (z (a ξ))⟫_ℂ = ⟪π x ξ,b (a ξ)⟫_ℂ := by
    refine closure_minimal (t := {v : H | ⟪ξ,b (z v)⟫_ℂ = ⟪π x ξ,b v⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hd
    rintro v ⟨A,c,rfl⟩
    let y := π (j A (diagonal c))
    have hy : Commute b y := by
      unfold y
      rw [diagonal_sum,map_sum]
      apply Commute.sum_right
      intro i _
      rw [map_smul]
      exact (hc A i).smul_right _
    change ⟪ξ,b (z (y ξ))⟫_ℂ = ⟪π x ξ,(b*y) ξ⟫_ℂ
    rw [hy.eq,h y (normalInclusion π _).property]
  exact (h a ha).trans he

end
end Entropy
