import Entropy.Matrix.Atoms
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace Entropy
open Matrix Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {M : AlgebraData}

def labelEquiv (I : Type) : I ≃ (Σ _ : I, Unit) where
  toFun i := ⟨i,()⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

def labelReindex (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →⋆ₐ[ℂ] Matrix (Σ _ : I, Unit) (Σ _ : I, Unit) ℂ where
  __ := (reindexAlgEquiv ℂ ℂ (labelEquiv I)).toAlgHom
  map_star' _ := rfl

structure LabelPartition (I : Type) [Fintype I] [DecidableEq I] (M : AlgebraData) where
  atom : I → M
  total : ∑ i, atom i = 1
  ortho : ∀ i j, atom i * atom j = if i = j then atom j else 0
  adj : ∀ i, star (atom i) = atom i

variable (a : LabelPartition I M)

def labelHom : (sumAlgebra (fun _ : I => Unit)).carrier →⋆ₐ[ℂ] M where
  toFun X := ∑ i, X i () () • a.atom i
  map_zero' := by
    change (∑ i, (0 : ℂ) • a.atom i) = 0
    simp
  map_one' := by
    change (∑ i, (1 : Matrix Unit Unit ℂ) () () • a.atom i) = 1
    simp [a.total]
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_mul' := by
    intro X Y
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_eq_single i]
    · simp [Matrix.mul_apply,a.ortho,smul_smul,mul_comm]
    · intro j _ hj
      simp [a.ortho,Ne.symm hj]
    · simp
  commutes' := by
    intro z
    simp [Algebra.algebraMap_eq_smul_one,← Finset.smul_sum,a.total]
  map_star' := by
    intro X
    rw [star_sum]
    apply sum_congr rfl
    intro i _
    rw [star_smul,a.adj]
    rfl

def labelChannel : Channel (fullMatrix I) M :=
  (homChannel (labelHom a)).comp ((sumRetract (fun _ : I => Unit)).project.comp
    (homChannel (labelReindex I)))

theorem label_apply (X : Matrix I I ℂ) : labelChannel a X = ∑ i, X i i • a.atom i := rfl

theorem label_single (i j : I) :
    labelChannel a (single i j 1) = if i = j then a.atom i else 0 := by
  rw [label_apply,sum_eq_single i]
  · by_cases h : i = j <;> simp [h,Ne.symm]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

variable {G K C : Type} [DecidableEq G] [DecidableEq K] [Fintype K] [CommSemiring C]
  [StarRing C] (j : C →+* M) (hj : ∀ x, star (j x) = j (star x))
  (P : G → K → C) (hp : ∀ g, ∑ i, P g i = 1)
  (ho : ∀ g i k, P g i * P g k = if i = k then P g k else 0)
  (hs : ∀ g i, star (P g i) = P g i)

include hj hp ho hs in
def joinedPartition (A : Finset G) : LabelPartition (Config A K) M where
  atom w := j (wordAtom P A w)
  total := by rw [← map_sum,wordAtom_sum P hp,map_one]
  ortho := by
    intro u v
    rw [← map_mul,wordAtom_mul P ho (Subset.refl A)]
    change j (if u = v then _ else 0) = _
    split <;> simp
  adj := by
    intro u
    rw [hj]
    simp [wordAtom,star_prod,hs]

end
end Entropy
