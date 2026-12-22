import Entropy.Matrix.TensorExtension

namespace Entropy
open Matrix Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {B M : AlgebraData}

theorem label_blocks (a : LabelPartition I M) : HasBlocks id (labelChannel a) := by
  constructor
  · intro i j h
    change i ≠ j at h
    rw [label_single,if_neg h]
  intro i j k l
  rw [label_single,label_single,label_single]
  by_cases hi : i = j
  · subst j
    by_cases hk : i = k
    · subst k
      by_cases hl : i = l
      · subst l
        simp [a.ortho]
      · simp [hl]
    · simp [hk,a.ortho,apply_ite]
  · simp [hi]

theorem label_lift [FiniteDimensional ℂ B] (v : Channel (fullMatrix I) B)
    (h : HasBlocks id v) (hs : Function.Surjective v)
    (hd : Fintype.card (PairsOf (id : I → I)) = Module.finrank ℂ B)
    (a : LabelPartition I M) :
    ∃ f : B →⋆ₐ[ℂ] M, ∀ X, f (v X) = labelChannel a X := by
  obtain ⟨g,hg,hr⟩ := pinch_section id v h hs hd
  have he (x : B) : pinch id (g x) = g x := (hg (g x)).symm.trans (congrArg g (hr x))
  let w := labelChannel a
  refine ⟨{ toFun := fun x => w (g x)
            map_zero' := by rw [map_zero,map_zero]
            map_one' := by rw [map_one,w.unital]
            map_add' := by intros; rw [map_add,map_add]
            map_mul' := ?_
            commutes' := ?_
            map_star' := by intro x; rw [map_star,channel_star] },?_⟩
  · intro x y
    rw [map_mul,← pinch_multiply id w (label_blocks a),he]
  · intro z
    rw [AlgHomClass.commutes,Algebra.algebraMap_eq_smul_one,map_smul,w.unital,
      Algebra.algebraMap_eq_smul_one]
  · intro X
    change w (g (v X)) = _
    rw [hg,pinch_preserves id w (label_blocks a)]

def scalarEmbed (I : Type) [Fintype I] [DecidableEq I] :
    (sumAlgebra (fun _ : I => Unit)).carrier →⋆ₐ[ℂ] Matrix I I ℂ where
  toFun X := diagonal fun i => X i () ()
  map_zero' := diagonal_zero
  map_one' := by
    change diagonal (fun _ : I => (1 : Matrix Unit Unit ℂ) () ()) = 1
    simp
  map_add' := by intro X Y; ext i j; simp [diagonal_apply,ite_add_ite]
  map_mul' := by intro X Y; rw [diagonal_mul_diagonal]; simp [Matrix.mul_apply]
  commutes' := by
    intro z
    ext i j
    simp [Algebra.algebraMap_eq_smul_one,diagonal_apply,Matrix.one_apply]
  map_star' := by
    intro X
    ext i j
    by_cases h : i = j <;> simp [h,eq_comm]

theorem label_embed (a : LabelPartition I M) (X : (sumAlgebra (fun _ : I => Unit)).carrier) :
    labelChannel a (scalarEmbed I X) = labelHom a X := by
  rw [label_apply]
  simp only [scalarEmbed,StarAlgHom.coe_mk,diagonal_apply_eq]
  rfl

end
end Entropy
