import Entropy.Matrix.PolarExchange

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

theorem polar_weighted_exchange {x y : H} {c : ℝ} (hc : 0 < c)
    (hx : x + y ∈ S.toClosedSubmodule)
    (hy : I • (x - y) ∈ S.toClosedSubmodule)
    (hp : ∀ w ∈ S.toClosedSubmodule, ⟪y,w⟫_ℂ = ↑(c^2 : ℝ) * ⟪w,x⟫_ℂ) :
    polarJ S y = c • x := by
  let d : ℝ := (1+c^2)⁻¹
  have h (w : H) (hw : w ∈ S.toClosedSubmodule) :
      ⟪y,w⟫_ℝ = c^2 * ⟪x,w⟫_ℝ ∧ ⟪I • y,w⟫_ℝ = -(c^2 * ⟪I • x,w⟫_ℝ) := by
    rw [inner_real_eq_re_inner,inner_real_eq_re_inner,inner_real_eq_re_inner,
      inner_real_eq_re_inner,inner_smul_left,inner_smul_left,hp w hw,
      ← inner_conj_symm (𝕜 := ℂ) x w]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, I_re, I_im]
    constructor <;> ring
  have hd : 1 = d * (1+c^2) := (inv_mul_cancel₀ (by positivity : 1+c^2 ≠ 0)).symm
  have h₁ : tomitaDifference S x = (2*d) • y := by
    apply difference_exchange S hx hy
    · intro w hw
      rw [inner_add_left,(h w hw).1,← one_add_mul,← mul_assoc,← hd,one_mul]
    intro w hw
    rw [smul_sub,inner_sub_left,(h w hw).2,sub_neg_eq_add,← one_add_mul,← mul_assoc,← hd,one_mul]
  have h₂ : tomitaDifference S y = (2*(d*c^2)) • x := by
    apply difference_exchange S (add_comm x y ▸ hx) (by rw [← neg_sub,smul_neg]; exact S.toClosedSubmodule.neg_mem hy)
    · intro w hw
      rw [inner_add_left,(h w hw).1]
      linear_combination (c^2 * ⟪x,w⟫_ℝ) * hd
    intro w hw
    rw [smul_sub,inner_sub_left,(h w hw).2]
    linear_combination -(c^2 * ⟪I • x,w⟫_ℝ) * hd
  apply polar_exchange S (t := c*(2*d)) (by unfold d; positivity)
  · rw [map_smul,h₁,smul_smul]
  rw [h₂,smul_smul,show 2*(d*c^2) = c*(2*d)*c by ring]

end
end Entropy
