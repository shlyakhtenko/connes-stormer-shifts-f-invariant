import Entropy.Matrix.TwoSite
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {G : Type} [DecidableEq G] {M N : AlgebraData}
  {D E : Finset G → Type} [∀ U, Fintype (D U)] [∀ U, DecidableEq (D U)]
  [∀ U, Fintype (E U)] [∀ U, DecidableEq (E U)]
  (f : M →ₗ[ℂ] N →ₗ[ℂ] ℂ) (u : ChannelFamily M D) (v : ChannelFamily N E)

def moduleSplit {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C) :
    (D A × E A) × (D B × E B) ≃ (D C × E C) where
  toFun x := (u.split h e (x.1.1,x.2.1),v.split h e (x.1.2,x.2.2))
  invFun x := (((u.split h e).symm x.1 |>.1,(v.split h e).symm x.2 |>.1),
    ((u.split h e).symm x.1 |>.2,(v.split h e).symm x.2 |>.2))
  left_inv x := by simp
  right_inv x := by simp


theorem module_joint_submodular (ρ : ∀ A, Density (D A × E A))
    (he : ∀ A i j, (ρ A).matrix i j =
      f (u.ch A (single j.1 i.1 1)) (v.ch A (single i.2 j.2 1))) :
    Submodular (fun A => vonEntropy (ρ A)) := by
  refine site_submodular (D := fun A => D A × E A)
    { state := ρ
      split := moduleSplit u v
      left := ?_
      right := ?_
      assoc := ?_ }
  · intro A B C h e
    apply density_ext
    ext i j
    rw [marginalA_entry,Fintype.sum_prod_type]
    simp only [relabel,Matrix.submatrix_apply,he]
    change ∑ k : D B, ∑ l : E B,
      f (u.ch C (single (u.split h e (j.1,k)) (u.split h e (i.1,k)) 1))
        (v.ch C (single (v.split h e (i.2,l)) (v.split h e (j.2,l)) 1)) =
      f (u.ch A (single j.1 i.1 1)) (v.ch A (single i.2 j.2 1))
    rw [← u.left h e j.1 i.1,← v.left h e i.2 j.2]
    simp only [map_sum,LinearMap.sum_apply]
    exact Finset.sum_comm
  · intro A B C h e
    apply density_ext
    ext i j
    rw [marginalB_entry,Fintype.sum_prod_type]
    simp only [relabel,Matrix.submatrix_apply,he]
    change ∑ k : D A, ∑ l : E A,
      f (u.ch C (single (u.split h e (k,j.1)) (u.split h e (k,i.1)) 1))
        (v.ch C (single (v.split h e (l,i.2)) (v.split h e (l,j.2)) 1)) =
      f (u.ch B (single j.1 i.1 1)) (v.ch B (single i.2 j.2 1))
    rw [← u.right h e j.1 i.1,← v.right h e i.2 j.2]
    simp only [map_sum,LinearMap.sum_apply]
    exact Finset.sum_comm
  · intro A B C U V W hab hbc huc hav eab ebc euc eav a b c
    exact Prod.ext (u.assoc hab hbc huc hav eab ebc euc eav a.1 b.1 c.1)
      (v.assoc hab hbc huc hav eab ebc euc eav a.2 b.2 c.2)

theorem module_joint_law (ρ : ∀ A B, Density (D A × E B))
    (he : ∀ A B i j, (ρ A B).matrix i j =
      f (u.ch A (single j.1 i.1 1)) (v.ch B (single i.2 j.2 1))) :
    Submodular (fun S : Finset (G ⊕ G) => vonEntropy (ρ S.toLeft S.toRight)) := by
  have dl {A B : Finset (G ⊕ G)} (h : Disjoint A B) : Disjoint A.toLeft B.toLeft :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp h (mem_toLeft.mp hx) (mem_toLeft.mp hy)
  have dr {A B : Finset (G ⊕ G)} (h : Disjoint A B) : Disjoint A.toRight B.toRight :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp h (mem_toRight.mp hx) (mem_toRight.mp hy)
  exact module_joint_submodular f (pullSites u toLeft dl (fun _ _ => toLeft_union))
    (pullSites v toRight dr (fun _ _ => toRight_union))
    (fun S => ρ S.toLeft S.toRight) (fun S => he _ _)
end
end Entropy
