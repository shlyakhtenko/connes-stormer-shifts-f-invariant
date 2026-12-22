import Entropy.Matrix.SignApproximation
namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (N : VonNeumannAlgebra H)

theorem selfadjoint_in_pieces {x : H →L[ℂ] H} (hx : x ∈ N) (hs : IsSelfAdjoint x) :
    x ∈ sSup (finitePieces N) := by
  let B := sSup (finitePieces N)
  have hc : IsClosed (B : Set (H →L[ℂ] H)) := by
    rw [← B.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).mul_const ‖x‖
  apply hc.closure_eq.le
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy,he⟩ := dyadic_approximation N n hx hs
  exact ⟨y,hy,by rw [dist_eq_norm]; exact he.trans_lt hn⟩

theorem pieces_exhaust : sSup (finitePieces N) = N := by
  refine le_antisymm (pieces_le N) ?_
  intro x hx
  let a : N.toStarSubalgebra := ⟨x,hx⟩
  let B := (sSup (finitePieces N)).toStarSubalgebra
  have h (y : selfAdjoint N.toStarSubalgebra) : y.val.val ∈ B :=
    selfadjoint_in_pieces N y.val.property (congrArg Subtype.val y.property.star_eq)
  have e := congrArg Subtype.val (realPart_add_I_smul_imaginaryPart a)
  change a.val ∈ B
  rw [← e]
  exact B.add_mem (h (realPart a)) (B.smul_mem (h (imaginaryPart a)) Complex.I)

theorem abelian_partition_limit (hc : ∀ x ∈ N, ∀ y ∈ N, Commute x y) :
    partitionLimit N := by
  obtain ⟨B,hB,_⟩ := projection_piece N 1 ⟨by exact one_mul _,star_one _⟩ N.one_mem
  refine ⟨finitePieces N,⟨B,hB⟩,directed_pieces N hc,?_,pieces_exhaust N⟩
  rintro _ ⟨_,I,fi,di,P,rfl⟩
  exact ⟨I,fi,di,P,⊥,scalar_matrix_factor,bot_le,(bot_sup_eq _).symm⟩

theorem center_partition_limit : partitionLimit (vnCenter N) :=
  abelian_partition_limit (vnCenter N) (fun x hx y hy =>
    ((vnCenter_iff N x).mp hx).2 y ((vnCenter_iff N y).mp hy).1)

end
end Entropy
