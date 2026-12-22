import Entropy.Matrix.PolarFixed

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

theorem polar_exchange {x y : H} {t : ℝ} (ht : 0 < t)
    (hx : tomitaDifference S x = t • y)
    (hy : tomitaDifference S y = t • x) : polarJ S y = x := by
  let z := tomitaAbsolute S x - t • x
  have he : tomitaAbsolute S z = -(t • z) := by
    dsimp only [z]
    rw [map_sub,← Complex.coe_smul,map_smul,Complex.coe_smul,absolute_square,hx,map_smul,hy,smul_sub,neg_sub,Complex.coe_smul]
  have hp : 0 ≤ ⟪tomitaAbsolute S z,z⟫_ℝ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg (tomitaSquare S))).2 z
  rw [he,inner_neg_left,real_inner_smul_left] at hp
  have hz : z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    (le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.mp hp) ht) real_inner_self_nonneg)
  have h := polar_difference S x
  rw [hx,sub_eq_zero.mp hz,← Complex.coe_smul,← Complex.coe_smul,map_smulₛₗ,
    Complex.conj_ofReal] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr ht.ne') h

theorem difference_exchange {x y : H} {d : ℝ}
    (hx : x + y ∈ S.toClosedSubmodule)
    (hy : I • (x - y) ∈ S.toClosedSubmodule)
    (hp : ∀ w ∈ S.toClosedSubmodule, ⟪x,w⟫_ℝ = d * ⟪x+y,w⟫_ℝ)
    (hq : ∀ w ∈ S.toClosedSubmodule, ⟪I • x,w⟫_ℝ = d * ⟪I • (x-y),w⟫_ℝ) :
    tomitaDifference S x = (2*d) • y := by
  let K := S.toClosedSubmodule
  have h₁ : realProj K x = d • (x+y) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact K.smul_mem d hx
    intro w hw
    rw [inner_sub_left,real_inner_smul_left,hp w hw,sub_self]
  have h₂ : realProj K (I • x) = d • I • (x-y) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact K.smul_mem d hy
    intro w hw
    rw [inner_sub_left,real_inner_smul_left,hq w hw,sub_self]
  have h₃ := proj_rotate K.mulI x
  rw [mulI_mulI_eq,h₂,smul_comm] at h₃
  have h₄ := smul_right_injective H I_ne_zero h₃.symm
  change realProj K x - realProj K.mulI x = _
  rw [h₁,h₄,← smul_sub,show x+y-(x-y) = (2:ℝ) • y by rw [two_smul]; abel,
    smul_smul,mul_comm]

end
end Entropy
