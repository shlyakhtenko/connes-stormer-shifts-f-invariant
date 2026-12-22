import Entropy.Matrix.CompareProjections
import Entropy.Matrix.MatchedLift

namespace Entropy
open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H}

theorem projection_weight (ξ : H) (ps : star p = p) (pp : p*p = p) :
    (vecForm ξ p).re = ‖p ξ‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.mul_apply,ps,pp]
  rfl

theorem factor_cover (ξ : H)
    (hf : ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (htr : ∀ a ∈ M, vecForm ξ (star a*a) = vecForm ξ (a*star a))
    (hp : p ∈ M) (hn : p ≠ 0) (ps : star p = p) (pp : p*p = p) :
    ∃ (n : ℕ) (a : Fin n → M.toStarSubalgebra), ∑ i, (a i).val*p*star (a i).val = 1 := by
  have hpos : 0 < (vecForm ξ p).re := by
    rw [projection_weight ξ ps pp]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hn (hsep p hp h)))
  obtain ⟨n,hn'⟩ := exists_nat_gt ((vecForm ξ 1).re / (vecForm ξ p).re)
  suffices h : ∀ n : ℕ, ∀ q ∈ M, star q = q → q*q = q →
      (vecForm ξ q).re < n*(vecForm ξ p).re →
      ∃ (m : ℕ) (a : Fin m → M.toStarSubalgebra), ∑ i, (a i).val*p*star (a i).val = q from
    h n 1 M.one_mem (star_one _) (one_mul _) ((div_lt_iff₀ hpos).mp hn')
  intro k
  induction k with
  | zero =>
    intro q _ qs qq hh
    rw [Nat.cast_zero,zero_mul,projection_weight ξ qs qq] at hh
    exact False.elim ((sq_nonneg _).not_gt hh)
  | succ k ih =>
    intro q hq qs qq hh
    obtain ⟨a,hm,ha,hr,hl,he⟩ := compare_projections M hf hp hq ps qs pp qq
    rcases he with he|he
    · have hl' := congrArg star hl
      rw [star_mul,qs] at hl'
      have ha' := congrArg star ha
      rw [star_mul,star_mul,star_star,mul_assoc] at ha'
      have hs := link_residual (a := star a) (by rw [star_star]; exact ha') hl' qs qq
      simp only [star_star] at hs
      have hw := htr a hm
      rw [he] at hw
      have hlt : (vecForm ξ (q-a*star a)).re < k*(vecForm ξ p).re := by
        rw [map_sub,Complex.sub_re,← hw]
        rw [Nat.cast_succ,add_mul,one_mul] at hh
        linarith
      obtain ⟨m,b,hb⟩ := ih _ (M.sub_mem hq (M.mul_mem hm (M.toStarSubalgebra.star_mem' hm)))
        hs.1 hs.2.1 hlt
      refine ⟨m+1,Fin.cons (⟨a,hm⟩ : M.toStarSubalgebra) b,?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hb,hr,add_sub_cancel]
    · refine ⟨1,fun _ => ⟨a,hm⟩,?_⟩
      simp [hr,he]

end
end Entropy
