import Entropy.Matrix.SpectralCut
import Entropy.Matrix.FinitePieces

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace Classical
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) {x : H →L[ℂ] H}

theorem vn_real_smul (hx : x ∈ N) (r : ℝ) : r • x ∈ N := by
  rw [← Complex.coe_smul]
  exact N.toStarSubalgebra.smul_mem hx _

variable [Nontrivial H]

set_option maxHeartbeats 1200000
theorem sign_remainder (hx : x ∈ N) (hs : IsSelfAdjoint x) :
    ∃ s ∈ sSup (finitePieces N), IsSelfAdjoint s ∧ ‖x + x - s‖ ≤ ‖x‖ := by
  obtain ⟨p,hp,hπ,he⟩ := sign_cut N x hx hs
  obtain ⟨B,hB,hb⟩ := projection_piece N p hπ hp
  let u := 1 - (p+p)
  have hu : IsSelfAdjoint u := (show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one _).sub
    (hπ.isSelfAdjoint.add hπ.isSelfAdjoint)
  have hm : u ∈ B := B.toStarSubalgebra.sub_mem B.one_mem (B.toStarSubalgebra.add_mem hb hb)
  have h1 : u * u = 1 := by
    have hpp : p * p = p := hπ.isIdempotentElem
    simp only [u,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,hpp]
    abel
  have hn : ‖u‖ = 1 := CStarRing.norm_of_mem_unitary
    (show u ∈ unitary (H →L[ℂ] H) from ⟨by rw [hu.star_eq,h1],by rw [hu.star_eq,h1]⟩)
  refine ⟨‖x‖ • u, (le_sSup hB) (vn_real_smul B hm _),IsSelfAdjoint.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint ‖x‖) hu,?_⟩
  have h := (norm_mul_le u (CFC.abs x + CFC.abs x - ‖x‖ • (1 : H →L[ℂ] H))).trans
    (mul_le_mul_of_nonneg_left (centered_norm x) (norm_nonneg u))
  change u * CFC.abs x = x at he
  rwa [mul_sub,mul_add,he,mul_smul_comm,mul_one,hn,one_mul] at h

omit [Nontrivial H] in
theorem pieces_le : sSup (finitePieces N) ≤ N := sSup_le (fun _ h => h.1)

theorem dyadic_approximation (n : ℕ) (hx : x ∈ N) (hs : IsSelfAdjoint x) :
    ∃ y ∈ sSup (finitePieces N), ‖x - y‖ ≤ (1/2 : ℝ)^n * ‖x‖ := by
  induction n generalizing x with
  | zero => exact ⟨0,(sSup (finitePieces N)).toStarSubalgebra.zero_mem,by simp⟩
  | succ n ih =>
    obtain ⟨s,hm,hsa,he⟩ := sign_remainder N hx hs
    have ha := N.toStarSubalgebra.sub_mem (N.toStarSubalgebra.add_mem hx hx) (pieces_le N hm)
    obtain ⟨y,hy,hu⟩ := ih ha ((hs.add hs).sub hsa)
    let B := sSup (finitePieces N)
    refine ⟨(1/2 : ℝ) • (s+y),vn_real_smul B (B.toStarSubalgebra.add_mem hm hy) _,?_⟩
    have hi : x - (1/2 : ℝ) • (s+y) = (1/2 : ℝ) • (x+x-s-y) := by module
    rw [hi,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),pow_succ]
    exact (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left he (by positivity))) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (by apply le_of_eq; ring)

end
end Entropy
