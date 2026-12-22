import Entropy.Tree.ProjectionLaw

namespace Entropy
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem product_covariant (Q D : G → H →L[ℂ] H)
    (hc : ∀ a b, Commute (Q a) (Q b)) (hd : ∀ a b, Commute (D a) (D b))
    (e : G ↪ G) (U : H → H)
    (hu : ∀ a v, U (Q (e a) v) = D a (U v))
    (A : Finset G) (v : H) :
    U (projFamilyProd Q hc (A.map e) v) = projFamilyProd D hd A (U v) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [projFamilyProd_empty]
  | @insert a A ha ih =>
    have hn : e a ∉ A.map e := by simpa using ha
    rw [Finset.map_insert,projFamilyProd_insert _ _ _ _ hn,projFamilyProd_insert _ _ _ _ ha,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hu,ih]

end
end Entropy
