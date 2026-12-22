import Entropy.Matrix.Matching
import Entropy.Matrix.Modular

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℂ (I × I)

def hsVector : Matrix I I ℂ ≃ₗ[ℂ] E where
  toFun X := WithLp.toLp 2 (fun p => X p.1 p.2)
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] in
theorem hs_inner (X Y : Matrix I I ℂ) :
    ⟪hsVector X,hsVector Y⟫_ℂ = (Xᴴ * Y).trace := by
  change (∑ p : I × I, Y p.1 p.2 * star (X p.1 p.2)) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,mul_comm]

def hsLeft : Matrix I I ℂ →ₗ[ℂ] E →ₗ[ℂ] E where
  toFun X := {
    toFun := fun x => hsVector (X * hsVector.symm x)
    map_add' := by intros; rw [map_add,Matrix.mul_add,map_add]
    map_smul' := by intros; simp }
  map_add' := by intros; apply LinearMap.ext; intro x; simp [Matrix.add_mul]
  map_smul' := by intros; apply LinearMap.ext; intro x; simp

def hsAdjoint : E →ₗ⋆[ℂ] E where
  toFun x := hsVector ((hsVector.symm x)ᴴ)
  map_add' := by intros; simp
  map_smul' := by intros; simp

def hsModel (D : Matrix I I ℂ) (hd : Dᴴ = D) (hn : (Dᴴ * D).trace = 1) :
    ModularModel (fullMatrix I) E where
  ξ := hsVector D
  norm := (hs_inner D D).trans hn
  act := hsLeft
  one x := by change hsVector (1 * hsVector.symm x) = x; simp
  mul a b x := by
    change hsVector (a * b * hsVector.symm x) = hsVector (a * hsVector.symm (hsVector (b * hsVector.symm x)))
    rw [LinearEquiv.symm_apply_apply,Matrix.mul_assoc]
  adjoint a x y := by
    obtain ⟨X,rfl⟩ := hsVector.surjective x
    obtain ⟨Y,rfl⟩ := hsVector.surjective y
    change ⟪_,hsVector (aᴴ * hsVector.symm (hsVector Y))⟫_ℂ =
      ⟪hsVector (a * hsVector.symm (hsVector X)),_⟫_ℂ
    simp only [LinearEquiv.symm_apply_apply,hs_inner,conjTranspose_mul,Matrix.mul_assoc]
  J := hsAdjoint
  invol x := by simp [hsAdjoint]
  anti x y := by
    obtain ⟨X,rfl⟩ := hsVector.surjective x
    obtain ⟨Y,rfl⟩ := hsVector.surjective y
    simp [hsAdjoint,hs_inner]
    exact trace_mul_comm _ _
  fixed := by simp [hsAdjoint,hd]
  commute a b x := by simp [hsLeft,hsAdjoint,Matrix.mul_assoc]

theorem hs_pairing (D : Matrix I I ℂ) (hd : Dᴴ = D) (hn : (Dᴴ * D).trace = 1)
    (X Y : Matrix I I ℂ) :
    (modularPair (hsModel D hd hn)).form X Y = (Dᴴ * (X * (D * Y))).trace := by
  rw [modular_formula]
  change ⟪hsVector D,hsLeft X (hsAdjoint (hsLeft Yᴴ (hsVector D)))⟫_ℂ = _
  simp [hsLeft,hsAdjoint,hs_inner,hd]

end
end Entropy
