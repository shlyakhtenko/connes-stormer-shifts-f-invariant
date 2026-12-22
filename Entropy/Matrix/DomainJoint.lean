import Entropy.Matrix.ModuleVariationalJoint
import Entropy.Matrix.GramChannel
import Entropy.Matrix.Partition
import Entropy.Tree.DomainTriple
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {M : AlgebraData} {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K]

theorem domain_joint_exists (u : Channel (fullMatrix I) M) (a : LabelPartition K M)
    (hc : ∀ k (x : M), a.atom k * x = x * a.atom k) :
    ∃ w : Channel (fullMatrix (I × K)) M, ∀ i j,
      w (single i j 1) = u (single i.1 j.1 1) * labelChannel a (single i.2 j.2 1) := by
  obtain ⟨b,h⟩ := unit_gram u
  let c (i j : I × K) := u (single i.1 j.1 1) * labelChannel a (single i.2 j.2 1)
  have hg (i j : I × K) : c i j = ∑ t, star (b t i.1 * a.atom i.2) * (b t j.1 * a.atom j.2) := by
    unfold c
    rw [h,Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    rw [star_mul,a.adj,hc,mul_assoc,mul_assoc,← mul_assoc (a.atom _),hc,mul_assoc (b _ _),a.ortho,label_single]
    split <;> simp_all only
  have hu : ∑ i, c i i = 1 := by
    unfold c
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,mul_one,← map_sum,Matrix.sum_single_one,(labelChannel a).unital,u.unital]
  exact ⟨gramChannel c (fun t i => b t i.1 * a.atom i.2) hg hu,fun i j => fromUnits_single c i j⟩

variable {G : Type} [DecidableEq G] {D E : Finset G → Type}
  [∀ U, Fintype (D U)] [∀ U, DecidableEq (D U)]
  [∀ U, Fintype (E U)] [∀ U, DecidableEq (E U)]
  (u : ChannelFamily M D) (v : ChannelFamily M E)
  (w : ∀ A B, Channel (fullMatrix (D A × E B)) M)
  (hw : ∀ A B i j, w A B (single i j 1) =
    u.ch A (single i.1 j.1 1) * v.ch B (single i.2 j.2 1))

def domainFamily (hw : ∀ A B i j, w A B (single i j 1) =
    u.ch A (single i.1 j.1 1) * v.ch B (single i.2 j.2 1)) :
    ChannelFamily M (fun A => D A × E A) where
  ch A := w A A
  split := moduleSplit u v
  assoc := by
    intro A B C U V W hab hbc huc hav eab ebc euc eav a b c
    exact Prod.ext (u.assoc hab hbc huc hav eab ebc euc eav a.1 b.1 c.1)
      (v.assoc hab hbc huc hav eab ebc euc eav a.2 b.2 c.2)
  left := by
    intro A B C h e i j
    rw [Fintype.sum_prod_type]
    simp only [hw,moduleSplit,Equiv.coe_fn_mk,← Finset.mul_sum,← Finset.sum_mul,
      u.left h e,v.left h e]
  right := by
    intro A B C h e i j
    rw [Fintype.sum_prod_type]
    simp only [hw,moduleSplit,Equiv.coe_fn_mk,← Finset.mul_sum,← Finset.sum_mul,
      u.right h e,v.right h e]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [∀ A, Nonempty (D A)] [∀ A, Nonempty (E A)]
  {L : Finset G → Type} [∀ A, Fintype (L A)] [∀ A, DecidableEq (L A)] [∀ A, Nonempty (L A)]
  (p : VectorPairing M H) (x : ChannelFamily M L)

def domainJ (U V F : Finset G) := vonEntropy (jointDensity p (x.ch U) (w V F))

include hw in
theorem domain_joint_ssa (A B C U V F : Finset G) :
    domainJ w p x (A ∪ U) (B ∪ V) (C ∪ F) + domainJ w p x (A ∩ U) (B ∩ V) (C ∩ F) ≤
      domainJ w p x A B C + domainJ w p x U V F := by
  have dl {A B : Finset (G ⊕ G)} (h : Disjoint A B) : Disjoint A.toLeft B.toLeft :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp h (mem_toLeft.mp hx) (mem_toLeft.mp hy)
  have dr {A B : Finset (G ⊕ G)} (h : Disjoint A B) : Disjoint A.toRight B.toRight :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp h (mem_toRight.mp hx) (mem_toRight.mp hy)
  let X := pullSites x toLeft dl (fun _ _ => toLeft_union)
  let W := domainFamily (pullSites u toLeft dl (fun _ _ => toLeft_union))
    (pullSites v toRight dr (fun _ _ => toRight_union))
    (fun S T => w S.toLeft T.toRight) (fun S T => hw _ _)
  let t (a b c : Finset G) := (a.disjSum (∅ : Finset G)).disjSum (b.disjSum c)
  have he (a b c) : twoSiteEntropy p X W (t a b c) = domainJ w p x a b c := by
    unfold t
    rw [twoSite_eval]
    change domainJ w p x (a.disjSum (∅ : Finset G)).toLeft (b.disjSum c).toLeft (b.disjSum c).toRight = _
    rw [toLeft_disjSum,toLeft_disjSum,toRight_disjSum]
  have hu : t A B C ∪ t U V F = t (A ∪ U) (B ∪ V) (C ∪ F) := by
    ext z
    rcases z with (z|z) | (z|z) <;> simp [t]
  have hi : t A B C ∩ t U V F = t (A ∩ U) (B ∩ V) (C ∩ F) := by
    ext z
    rcases z with (z|z) | (z|z) <;> simp [t]
  simpa only [hu,hi,he] using twoSite_submodular p X W (t A B C) (t U V F)

include hw in
theorem domain_joint_invariant (g : G ≃ G) (θ : M ≃⋆ₐ[ℂ] M)
    (hp : ∀ a b, p.form (θ a) (θ b) = p.form a b)
    (hx : Translates x g θ) (hu : Translates u g θ) (hv : Translates v g θ)
    (A B C : Finset G) :
    domainJ w p x (A.map g.toEmbedding) (B.map g.toEmbedding) (C.map g.toEmbedding) =
      domainJ w p x A B C := by
  obtain ⟨a,ha⟩ := hx A
  obtain ⟨b,hb⟩ := hu B
  obtain ⟨c,hc⟩ := hv C
  unfold domainJ
  rw [← relabel_entropy (Equiv.prodCongr a (Equiv.prodCongr b c))]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  change p.form (x.ch _ (single (a j.1) (a i.1) 1))
    (w _ _ (single (b i.2.1,c i.2.2) (b j.2.1,c j.2.2) 1)) =
    p.form (x.ch _ (single j.1 i.1 1)) (w _ _ (single i.2 j.2 1))
  simp only [hw,ha,hb,hc,← map_mul,hp]
end
end Entropy
