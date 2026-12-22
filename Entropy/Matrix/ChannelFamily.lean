import Entropy.Matrix.SiteDensity
import Entropy.Matrix.Pairing

namespace Entropy
open Finset Matrix
noncomputable section
variable {G : Type} [DecidableEq G] {M : AlgebraData} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Compatibility on matrix units. Adding a disjoint factor inserts its identity. -/
structure ChannelFamily (M : AlgebraData) (D : Finset G → Type)
    [∀ U, Fintype (D U)] [∀ U, DecidableEq (D U)] where
  ch : ∀ A, Channel (fullMatrix (D A)) M
  split : ∀ {A B C : Finset G}, Disjoint A B → A ∪ B = C → D A × D B ≃ D C
  left : ∀ {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C) (i j : D A),
    ∑ k : D B, ch C (single (split h e (i,k)) (split h e (j,k)) 1) = ch A (single i j 1)
  right : ∀ {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C) (i j : D B),
    ∑ k : D A, ch C (single (split h e (k,i)) (split h e (k,j)) 1) = ch B (single i j 1)
  assoc : ∀ {A B C U V W : Finset G}
    (hab : Disjoint A B) (hbc : Disjoint B C) (huc : Disjoint U C) (hav : Disjoint A V)
    (eab : A ∪ B = U) (ebc : B ∪ C = V) (euc : U ∪ C = W) (eav : A ∪ V = W)
    (a : D A) (b : D B) (c : D C),
    split huc euc (split hab eab (a,b),c) = split hav eav (a,split hbc ebc (b,c))

variable {D E : Finset G → Type} [∀ U, Fintype (D U)] [∀ U, DecidableEq (D U)]
  [∀ U, Fintype (E U)] [∀ U, DecidableEq (E U)]
  (p : VectorPairing M H) (u : ChannelFamily M D) (v : ChannelFamily M E)

def jointSplit {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C) :
    (D A × E A) × (D B × E B) ≃ (D C × E C) where
  toFun x := (u.split h e (x.1.1,x.2.1),v.split h e (x.1.2,x.2.2))
  invFun x := (((u.split h e).symm x.1 |>.1,(v.split h e).symm x.2 |>.1),
    ((u.split h e).symm x.1 |>.2,(v.split h e).symm x.2 |>.2))
  left_inv x := by simp
  right_inv x := by simp

variable [∀ U, Nonempty (D U)] [∀ U, Nonempty (E U)]

def jointSites : SiteDensity (fun U => D U × E U) where
  state A := jointDensity p (u.ch A) (v.ch A)
  split := jointSplit u v
  left := by
    intro A B C h e
    apply density_ext
    ext i j
    rw [marginalA_entry,Fintype.sum_prod_type]
    change ∑ k : D B, ∑ l : E B,
      p.form (u.ch C (single (u.split h e (j.1,k)) (u.split h e (i.1,k)) 1))
        (v.ch C (single (v.split h e (i.2,l)) (v.split h e (j.2,l)) 1)) =
      p.form (u.ch A (single j.1 i.1 1)) (v.ch A (single i.2 j.2 1))
    rw [← u.left h e j.1 i.1,← v.left h e i.2 j.2]
    simp only [map_sum,LinearMap.sum_apply]
    exact Finset.sum_comm
  right := by
    intro A B C h e
    apply density_ext
    ext i j
    rw [marginalB_entry,Fintype.sum_prod_type]
    change ∑ k : D A, ∑ l : E A,
      p.form (u.ch C (single (u.split h e (k,j.1)) (u.split h e (k,i.1)) 1))
        (v.ch C (single (v.split h e (l,i.2)) (v.split h e (l,j.2)) 1)) =
      p.form (u.ch B (single j.1 i.1 1)) (v.ch B (single i.2 j.2 1))
    rw [← u.right h e j.1 i.1,← v.right h e i.2 j.2]
    simp only [map_sum,LinearMap.sum_apply]
    exact Finset.sum_comm
  assoc := by
    intro A B C U V W hab hbc huc hav eab ebc euc eav a b c
    exact Prod.ext (u.assoc hab hbc huc hav eab ebc euc eav a.1 b.1 c.1)
      (v.assoc hab hbc huc hav eab ebc euc eav a.2 b.2 c.2)

theorem joint_submodular :
    Submodular (fun A => vonEntropy (jointDensity p (u.ch A) (v.ch A))) :=
  site_submodular (jointSites p u v)

theorem joint_invariant (g : G ≃ G) (θ : M ≃⋆ₐ[ℂ] M)
    (hp : ∀ a b, p.form (θ a) (θ b) = p.form a b)
    (du : ∀ A, D A ≃ D (A.map g.toEmbedding))
    (dv : ∀ A, E A ≃ E (A.map g.toEmbedding))
    (hu : ∀ A i j, u.ch (A.map g.toEmbedding) (single (du A i) (du A j) 1) =
      θ (u.ch A (single i j 1)))
    (hv : ∀ A i j, v.ch (A.map g.toEmbedding) (single (dv A i) (dv A j) 1) =
      θ (v.ch A (single i j 1))) (A : Finset G) :
    vonEntropy (jointDensity p (u.ch (A.map g.toEmbedding)) (v.ch (A.map g.toEmbedding))) =
      vonEntropy (jointDensity p (u.ch A) (v.ch A)) := by
  refine site_invariance (jointSites p u v) g ?_ A
  intro B
  refine ⟨Equiv.prodCongr (du B) (dv B),density_ext ?_⟩
  ext i j
  change p.form (u.ch (B.map g.toEmbedding) (single (du B j.1) (du B i.1) 1))
    (v.ch (B.map g.toEmbedding) (single (dv B i.2) (dv B j.2) 1)) = _
  rw [hu,hv,hp]
  rfl

end
end Entropy
