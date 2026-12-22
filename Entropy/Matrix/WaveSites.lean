import Entropy.Matrix.WaveUnits
import Entropy.Matrix.ConcreteBlocks
import Mathlib.Analysis.InnerProductSpace.StarOrder

namespace Entropy
open Matrix
noncomputable section
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]

def waveAlgebra (Ω : Type) : AlgebraData where
  carrier := Wave Ω →L[ℂ] Wave Ω

def waveChannel (g : G) : Channel (fullMatrix I) (waveAlgebra (G → I)) :=
  gramChannel (T := waveAlgebra (G → I)) (waveUnit g)
    (fun _ : Unit => waveUnit g (Classical.arbitrary I))
    (by
      intro i j
      rw [Fintype.sum_unique]
      change waveUnit g i j = star (waveUnit g (Classical.arbitrary I) i) *
        waveUnit g (Classical.arbitrary I) j
      rw [waveUnit_star,waveUnit_mul,if_pos rfl])
    (waveUnit_total g)

theorem wave_entry (g : G) (i j : I) :
    waveChannel g (single i j 1) = waveUnit g i j :=
  fromUnits_single (T := waveAlgebra (G → I)) (waveUnit g) _ _

def waveSite (g : G) : Matrix I I ℂ →⋆ₐ[ℂ] (Wave (G → I) →L[ℂ] Wave (G → I)) :=
  homOfUnits (waveChannel g) (by
    intro i j k l
    rw [wave_entry,wave_entry,wave_entry]
    exact waveUnit_mul g i j k l)

theorem wave_single (g : G) (i j : I) :
    waveSite g (single i j 1) = waveUnit g i j := wave_entry g i j

theorem wave_sites_commute (g h : G) (hne : g ≠ h) (x y : Matrix I I ℂ) :
    Commute (waveSite g x) (waveSite h y) := by
  have he (a : G) (i j : I) (z : ℂ) : waveSite a (single i j z) = z • waveUnit a i j := by
    rw [← wave_single,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  induction x using Matrix.induction_on' with
  | h_zero => rw [map_zero]; exact Commute.zero_left _
  | h_add x y hx hy => rw [map_add]; exact hx.add_left hy
  | h_std_basis i j z =>
    induction y using Matrix.induction_on' with
    | h_zero => rw [map_zero]; exact Commute.zero_right _
    | h_add x y hx hy => rw [map_add]; exact hx.add_right hy
    | h_std_basis k l w =>
      rw [he,he]
      exact ((waveUnit_commute g h hne i j k l).smul_left z).smul_right w

end
end Entropy
