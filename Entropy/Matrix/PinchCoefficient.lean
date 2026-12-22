import Entropy.Matrix.ModularEigen
import Entropy.Matrix.SpectralGeneration

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  (q : I → ℝ) (hq : ∀ i, q i ≠ 0)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (s : ModularModel (vnData (normalClosure π)) H)
  (hs : ∀ (a : (normalClosure π).toStarSubalgebra) x, s.act a x = a.val x)
  (he : ∀ A X, s.J (π (j A X) s.ξ) = π (j A (weightedStar (blockWeight q) X)) s.ξ)

include hs he hq in
theorem pinch_coefficient (P : Channel T T) (hd : Dense (⋃ A, Set.range (j A)))
    (hP : ∀ A i k, P (j A (single i k 1)) =
      if blockWeight q i ^ 2 = blockWeight q k ^ 2 then j A (single i k 1) else 0)
    (a : H →L[ℂ] H) (ha : a ∈ stateCentralizer (normalClosure π) s.ξ) (x : T) :
    ⟪s.ξ,π (P x) (a s.ξ)⟫_ℂ = ⟪s.ξ,π x (a s.ξ)⟫_ℂ := by
  obtain ⟨ha',ht⟩ := (stateCentralizer_iff _ _ _).mp ha
  have hc := channel_continuous P
  refine hd.denseRange_val.induction_on (p := fun z =>
    ⟪s.ξ,π (P z) (a s.ξ)⟫_ℂ = ⟪s.ξ,π z (a s.ξ)⟫_ℂ)
    x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨y,hy⟩
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hy
  change ⟪s.ξ,π (P (j A X)) (a s.ξ)⟫_ℂ = ⟪s.ξ,π (j A X) (a s.ξ)⟫_ℂ
  clear hy
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [map_add,ContinuousLinearMap.add_apply,inner_add_right,hx,hy]
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,hP]
    split
    · rfl
    next h =>
      have hi := word_eigen π q j s hs he A i k
      have hh := hi.2 a ha'
      let t := (blockWeight q i / blockWeight q k)^2
      let b := π (j A (single i k 1))
      change ⟪s.ξ,b (a s.ξ)⟫_ℂ = (t : ℂ) * ⟪s.ξ,a (b s.ξ)⟫_ℂ at hh
      rw [ht b hi.1] at hh
      have ht' : t ≠ 1 := by
        unfold t
        rw [div_pow]
        exact fun e => h ((div_eq_one_iff_eq (pow_ne_zero 2 (blockWeight_ne q hq k))).mp e)
      have hw : ⟪s.ξ,b (a s.ξ)⟫_ℂ = 0 := by
        by_contra hn
        exact ht' (Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact mul_right_cancel₀ hn (hh.symm.trans (one_mul _).symm)))
      simp only [map_smul,smul_zero,map_zero,ContinuousLinearMap.zero_apply,inner_zero_right,
        ContinuousLinearMap.smul_apply,inner_smul_right]
      change 0 = z * ⟪s.ξ,b (a s.ξ)⟫_ℂ
      rw [hw,mul_zero]

end
end Entropy
