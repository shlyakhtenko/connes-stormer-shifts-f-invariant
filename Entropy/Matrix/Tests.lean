import Entropy.Matrix.SumIndependence

namespace Entropy
open Matrix
noncomputable section
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (p : VectorPairing M H) (u : Channel (fullMatrix ι) M)

local instance inhabitedSum {β : Type} [Nonempty β] {t : β → Type}
    [∀ i, Nonempty (t i)] : Nonempty (Σ i, t i) :=
  ⟨⟨Classical.arbitrary β,Classical.arbitrary _⟩⟩

def sumTestValues : Set ℝ :=
  {x | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (d : α → Type) (_ : ∀ a, Fintype (d a)) (_ : ∀ a, DecidableEq (d a))
    (_ : ∀ a, Nonempty (d a)) (w : Channel (sumAlgebra d) M),
    conditionalEntropy (jointDensity p u (w.comp (sumRetract d).project)) = x}

def oneBlock (γ : Type) [Fintype γ] [DecidableEq γ] :
    (sumAlgebra (fun _ : Unit => γ)).carrier ≃⋆ₐ[ℂ] Matrix γ γ ℂ where
  toFun f := f ()
  invFun X _ := X
  left_inv f := by funext i; cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem sum_tests_eq : sumTestValues p u = matrixTestValues p u := by
  ext x
  constructor
  · rintro ⟨α,fa,da,na,d,fd,dd,nd,w,rfl⟩
    exact ⟨Σ a, d a,_,_,_,w.comp (sumRetract d).project,rfl⟩
  rintro ⟨γ,fg,dg,ng,v,rfl⟩
  let d := fun _ : Unit => γ
  let e : Channel (sumAlgebra d) (fullMatrix γ) := homChannel (oneBlock γ)
  let i : Channel (fullMatrix γ) (sumAlgebra d) := homChannel (oneBlock γ).symm
  let a : MatrixRetract (fullMatrix γ) (Σ t, d t) :=
    { project := e.comp (sumRetract d).project
      embed := (sumRetract d).embed.comp i
      retract := by
        intro z
        change e ((sumRetract d).project ((sumRetract d).embed (i z))) = z
        rw [(sumRetract d).retract]
        rfl }
  let b : MatrixRetract (fullMatrix γ) γ :=
    ⟨matrixIdentity γ,matrixIdentity γ,fun _ => rfl⟩
  refine ⟨Unit,inferInstance,inferInstance,⟨()⟩,d,fun _ => fg,fun _ => dg,fun _ => ng,v.comp e,?_⟩
  exact retract_independence p u a b v

theorem sum_test_infimum :
    sInf (sumTestValues p u) = sInf (matrixTestValues p u) := by rw [sum_tests_eq]

end
end Entropy
