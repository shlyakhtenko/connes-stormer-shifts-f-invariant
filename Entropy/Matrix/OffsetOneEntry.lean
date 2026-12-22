import Entropy.Matrix.StationaryOffsets
namespace Entropy
open Finset Matrix
noncomputable section
local notation "Γ" => FreeGroup Unit
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {T M : AlgebraData} (S : TensorSystem Γ T) {n : ℕ} [NeZero n]
  (u : Channel (fullMatrix I) (S.block (lineBlock n)).toAlgebraData)
  (φ : Channel T M)
  (v : ChannelFamily M (fun A : Finset Γ => Config A (Option I)))
  (hv : ∀ A (x y : Config A (Option I)), v.ch A (single x y 1) =
        (n : ℝ)⁻¹ • ∑ j : ZMod n, φ (tensorWord (offsetUnits S u j) x y))

def singleConfig {F : Type} : F ≃ Config ({1} : Finset Γ) F where
  toFun x _ := x
  invFun y := y ⟨1,mem_singleton_self _⟩
  left_inv _ := rfl
  right_inv y := by
    funext i
    exact congrArg y (Subtype.ext (mem_singleton.mp i.property).symm)

theorem two_weight_sum {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (a b : K) (i : ZMod n) :
    (n : ℝ)⁻¹ • ∑ j : ZMod n, (if i = j then a else b) =
      (n : ℝ)⁻¹ • a + (1 - (n : ℝ)⁻¹) • b := by
  have e (j : ZMod n) : (if i = j then a else b) = (if i = j then a-b else 0) + b := by
    split <;> simp
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,card_univ,offset_count,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_add,smul_smul,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n),
    one_smul,smul_sub,sub_smul,one_smul]
  abel

omit [Nonempty I] in
include hv in
theorem offset_one_entry (x y : Option I) :
    v.ch {1} (single (singleConfig x) (singleConfig y) 1) =
      (n : ℝ)⁻¹ • blankEntry True (fun i j => φ (S.incl (lineBlock n) (u (single i j 1)))) x y +
      (1 - (n : ℝ)⁻¹) • blankEntry False
        (fun i j => φ (S.incl (lineBlock n) (u (single i j 1)))) x y := by
  rw [hv,← two_weight_sum _ _ (offsetClass n 1)]
  congr 1
  apply sum_congr rfl
  intro j _
  have e : tensorWord (offsetUnits S u j) (singleConfig x) (singleConfig y) =
      (offsetUnits S u j).unit 1 x y := by simp [singleConfig,tensorWord,wordEntry]
  rw [e]
  cases x <;> cases y <;> by_cases h : offsetClass n 1 = j <;>
    simp [offsetUnits,blankEntry,h,wordSlot,φ.unital]
end
end Entropy
