import Entropy.Matrix.TensorWord
import Entropy.Matrix.Symmetry
import Entropy.Tree.ConditionalLimit

namespace Entropy
open Finset Matrix
noncomputable section
variable {G Γ : Type} [DecidableEq G] [DecidableEq Γ] {M : AlgebraData}
  {D E : Finset G → Type} [∀ A, Fintype (D A)] [∀ A, DecidableEq (D A)]
  [∀ A, Fintype (E A)] [∀ A, DecidableEq (E A)]

def pullSites (u : ChannelFamily M D) (f : Finset Γ → Finset G)
    (hd : ∀ {A B}, Disjoint A B → Disjoint (f A) (f B))
    (hu : ∀ A B, f (A ∪ B) = f A ∪ f B) :
    ChannelFamily M (fun A => D (f A)) where
  ch A := u.ch (f A)
  split h e := u.split (hd h) ((hu _ _).symm.trans (congrArg f e))
  left h e := u.left (hd h) ((hu _ _).symm.trans (congrArg f e))
  right h e := u.right (hd h) ((hu _ _).symm.trans (congrArg f e))
  assoc hab hbc huc hav eab ebc euc eav := u.assoc (hd hab) (hd hbc) (hd huc) (hd hav)
    ((hu _ _).symm.trans (congrArg f eab)) ((hu _ _).symm.trans (congrArg f ebc))
    ((hu _ _).symm.trans (congrArg f euc)) ((hu _ _).symm.trans (congrArg f eav))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [∀ A, Nonempty (D A)] [∀ A, Nonempty (E A)]
  (p : VectorPairing M H) (u : ChannelFamily M D) (v : ChannelFamily M E)

def twoSiteEntropy (A : Finset (G ⊕ G)) :=
  vonEntropy (jointDensity p (u.ch A.toLeft) (v.ch A.toRight))

theorem twoSite_submodular : Submodular (twoSiteEntropy p u v) := by
  have dl {A B : Finset (G ⊕ G)} (h : Disjoint A B) : Disjoint A.toLeft B.toLeft :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp h (mem_toLeft.mp hx) (mem_toLeft.mp hy)
  have dr {A B : Finset (G ⊕ G)} (h : Disjoint A B) : Disjoint A.toRight B.toRight :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp h (mem_toRight.mp hx) (mem_toRight.mp hy)
  exact joint_submodular p (pullSites u toLeft dl (fun _ _ => toLeft_union))
    (pullSites v toRight dr (fun _ _ => toRight_union))

theorem twoSite_eval (A B : Finset G) :
    twoSiteEntropy p u v (A.disjSum B) = vonEntropy (jointDensity p (u.ch A) (v.ch B)) := by
  exact congrArg₂ (fun U V => vonEntropy (jointDensity p (u.ch U) (v.ch V)))
    toLeft_disjSum toRight_disjSum

def Translates (g : G ≃ G) (θ : M ≃⋆ₐ[ℂ] M) : Prop :=
  ∀ A, ∃ e : D A ≃ D (A.map g.toEmbedding), ∀ i j,
    u.ch (A.map g.toEmbedding) (single (e i) (e j) 1) = θ (u.ch A (single i j 1))

theorem twoSite_invariant (g : G ≃ G) (θ : M ≃⋆ₐ[ℂ] M)
    (hp : ∀ a b, p.form (θ a) (θ b) = p.form a b)
    (hu : Translates u g θ) (hv : Translates v g θ) (C : Finset (G ⊕ G)) :
    twoSiteEntropy p u v (C.map (Equiv.sumCongr g g).toEmbedding) = twoSiteEntropy p u v C := by
  suffices he : ∀ A B : Finset G, twoSiteEntropy p u v
      ((A.disjSum B).map (Equiv.sumCongr g g).toEmbedding) = twoSiteEntropy p u v (A.disjSum B) by
    simpa only [toLeft_disjSum_toRight] using he C.toLeft C.toRight
  intro A B
  have hm : (A.disjSum B).map (Equiv.sumCongr g g).toEmbedding =
      (A.map g.toEmbedding).disjSum (B.map g.toEmbedding) := by
    ext x
    cases x <;> simp [mem_map_equiv]
  rw [hm,twoSite_eval,twoSite_eval]
  obtain ⟨a,ha⟩ := hu A
  obtain ⟨b,hb⟩ := hv B
  rw [← relabel_entropy (Equiv.prodCongr a b)]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  change p.form (u.ch _ (single (a j.1) (a i.1) 1))
    (v.ch _ (single (b i.2) (b j.2) 1)) = _
  rw [ha,hb,hp]
  rfl

theorem entropy_trivial_right {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty κ] [Subsingleton κ]
    (ρ : Density (ι × κ)) : vonEntropy ρ = vonEntropy (marginalA ρ) := by
  letI : Unique κ := { default := Classical.arbitrary κ, uniq := fun _ => Subsingleton.elim _ _ }
  rw [← relabel_entropy (Equiv.prodUnique ι κ).symm ρ]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  rw [marginalA_entry,Fintype.sum_unique]
  rfl

theorem twoSite_first [Subsingleton (E ∅)] (A : Finset G) :
    twoSiteEntropy p u v (A.disjSum ∅) = matrixSiteEntropy p (u.ch A) := by
  rw [twoSite_eval,entropy_trivial_right,pairing_fixed_left p (u.ch A) (v.ch ∅) (u.ch A)]
  rfl

theorem twoSite_second [Subsingleton (D ∅)] (hs : ∀ a b, p.form a b = p.form b a)
    (B : Finset G) :
    twoSiteEntropy p u v ((∅ : Finset G).disjSum B) = matrixSiteEntropy p (v.ch B) := by
  rw [twoSite_eval,joint_entropy_exchange p hs,entropy_trivial_right,
    pairing_fixed_left p (v.ch B) (u.ch ∅) (v.ch B)]
  rfl

end
end Entropy
