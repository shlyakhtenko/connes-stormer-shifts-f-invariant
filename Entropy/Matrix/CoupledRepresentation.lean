import Entropy.Matrix.CoupledActions

namespace Entropy
open scoped InnerProductSpace ComplexOrder
open MulOpposite
noncomputable section
variable {M A B : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (u : Channel A M) (v : Channel B M)

theorem couple_ext {a b : couplingSpace p u v}
    (h : ∀ x y, ⟪couple p u v x y,a⟫_ℂ = ⟪couple p u v x y,b⟫_ℂ) : a = b := by
  apply ext_inner_left ℂ
  exact kernel_induction (couplingKernel p u v)
    (P := fun z => ⟪z,a⟫_ℂ = ⟪z,b⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop))
    (by simp) (fun x y hx hy => by dsimp only at *; rw [inner_add_left,inner_add_left,hx,hy])
    (fun r x hx => by dsimp only at *; rw [inner_smul_left,inner_smul_left,hx]) (fun i => h i.1 i.2)

theorem coupled_ext {S T : couplingSpace p u v →L[ℂ] couplingSpace p u v}
    (h : ∀ x y, S (couple p u v x y) = T (couple p u v x y)) : S = T := by
  apply ContinuousLinearMap.ext
  exact kernel_induction (couplingKernel p u v)
    (P := fun z => S z = T z) (isClosed_eq S.continuous T.continuous)
    (by simp) (fun x y hx hy => by dsimp only at *; rw [map_add,map_add,hx,hy])
    (fun r x hx => by dsimp only at *; rw [map_smul,map_smul,hx]) (fun i => h i.1 i.2)

def coupledLeft (a : A) := (left_coupling_operator p u v a).choose
def coupledRight (b : B) := (right_coupling_operator p u v b).choose

theorem coupled_left (a x : A) (y : B) :
    coupledLeft p u v a (couple p u v x y) = couple p u v (a*x) y :=
  (left_coupling_operator p u v a).choose_spec x y

theorem coupled_right (b : B) (x : A) (y : B) :
    coupledRight p u v b (couple p u v x y) = couple p u v x (y*b) :=
  (right_coupling_operator p u v b).choose_spec x y

theorem coupled_left_star (a : A) : coupledLeft p u v (star a) = star (coupledLeft p u v a) := by
  apply coupled_ext
  intro x y
  apply couple_ext
  intro r s
  rw [coupled_left,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    coupled_left,couple_inner,couple_inner,star_mul,mul_assoc]

theorem coupled_right_star (b : B) : coupledRight p u v (star b) = star (coupledRight p u v b) := by
  apply coupled_ext
  intro x y
  apply couple_ext
  intro r s
  rw [coupled_right,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    coupled_right,couple_inner,couple_inner,star_mul,mul_assoc]

theorem coupled_commute (a : A) (b : B) : Commute (coupledLeft p u v a) (coupledRight p u v b) := by
  apply coupled_ext
  intro x y
  simp only [ContinuousLinearMap.mul_apply,coupled_left,coupled_right]

def couplingLeftHom : A →⋆ₐ[ℂ] (couplingSpace p u v →L[ℂ] couplingSpace p u v) where
  toFun := coupledLeft p u v
  map_one' := by apply coupled_ext; intro x y; simp [coupled_left]
  map_zero' := by
    apply coupled_ext
    intro x y
    apply couple_ext
    intro r s
    simp [coupled_left,couple_inner]
  map_add' a b := by
    apply coupled_ext
    intro x y
    apply couple_ext
    intro r s
    simp [coupled_left,couple_inner,add_mul,mul_add,inner_add_right]
  map_mul' a b := by apply coupled_ext; intro x y; simp [coupled_left,mul_assoc]
  commutes' c := by
    apply coupled_ext
    intro x y
    apply couple_ext
    intro r s
    simp [coupled_left,couple_inner,Algebra.algebraMap_eq_smul_one]
  map_star' := coupled_left_star p u v

def couplingRightHom : B.carrierᵐᵒᵖ →⋆ₐ[ℂ] (couplingSpace p u v →L[ℂ] couplingSpace p u v) where
  toFun b := coupledRight p u v b.unop
  map_one' := by apply coupled_ext; intro x y; simp [coupled_right]
  map_zero' := by
    apply coupled_ext
    intro x y
    apply couple_ext
    intro r s
    simp [coupled_right,couple_inner]
  map_add' a b := by
    apply coupled_ext
    intro x y
    apply couple_ext
    intro r s
    simp [coupled_right,couple_inner,add_mul,mul_add,inner_add_right]
  map_mul' a b := by apply coupled_ext; intro x y; simp [coupled_right,mul_assoc]
  commutes' c := by
    apply coupled_ext
    intro x y
    apply couple_ext
    intro r s
    simp [coupled_right,couple_inner,Algebra.algebraMap_eq_smul_one]
  map_star' b := coupled_right_star p u v b.unop

def couplingVector := couple p u v 1 1

theorem coupling_coefficient (a : A) (b : B) :
    ⟪couplingVector p u v,couplingLeftHom p u v a
      (couplingRightHom p u v (op b) (couplingVector p u v))⟫_ℂ = p.form (u a) (v b) := by
  change ⟪couple p u v 1 1,coupledLeft p u v a (coupledRight p u v b (couple p u v 1 1))⟫_ℂ = _
  rw [coupled_right,coupled_left,couple_inner,star_one,one_mul,mul_one,one_mul,star_one,mul_one]

theorem coupling_unit :
    ⟪couplingVector p u v,couplingVector p u v⟫_ℂ = 1 := by
  unfold couplingVector
  rw [couple_inner,star_one,one_mul,star_one,one_mul,u.unital,v.unital,p.unit]

theorem coupling_mirror (τ : M → ℂ) (hp : ∀ x y, p.form x y = τ (x*y))
    (a : A) (b : B) (he : u a = v b)
    (ha : ∀ x, u (x*a) = u x * u a) (hb : ∀ y, v (b*y) = v b * v y) :
    couplingLeftHom p u v a (couplingVector p u v) =
    couplingRightHom p u v (op b) (couplingVector p u v) := by
  change coupledLeft p u v a (couple p u v 1 1) = coupledRight p u v b (couple p u v 1 1)
  rw [coupled_left,coupled_right,one_mul,mul_one]
  apply couple_ext
  intro x y
  rw [couple_inner,couple_inner,one_mul,mul_one,ha,hb,hp,hp,he,mul_assoc]

theorem coupling_cyclic :
    Dense (Submodule.span ℂ {z | ∃ a : A, ∃ b : B, couplingRightHom p u v (op b)
      (couplingLeftHom p u v a (couplingVector p u v)) = z} : Set (couplingSpace p u v)) := by
  apply (kernel_dense (couplingKernel p u v)).mono
  apply Submodule.span_mono
  rintro _ ⟨⟨x,y⟩,rfl⟩
  refine ⟨x,y,?_⟩
  change coupledRight p u v y (coupledLeft p u v x (couple p u v 1 1)) = couple p u v x y
  rw [coupled_left,coupled_right,one_mul,mul_one]

end
end Entropy
