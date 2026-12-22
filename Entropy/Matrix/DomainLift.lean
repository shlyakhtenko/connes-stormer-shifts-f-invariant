import Entropy.Matrix.DomainGeneration
import Entropy.Matrix.PinchedModel
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (π : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (N : VonNeumannAlgebra H)
  (hn : N ≤ normalClosure π) {I : Type} [Fintype I] [DecidableEq I]

include hn in
theorem domain_lift_channel (u : Channel (fullMatrix I) M)
    (h : ∀ i j, π (u (single i j 1)) ∈ N) :
    ∃ v : Channel (fullMatrix I) (vnData N), ∀ x,
      (v x : N.toStarSubalgebra).val = π (u x) := by
  let B := normalClosure π
  let f : N.toStarSubalgebra →⋆ₐ[ℂ] B.toStarSubalgebra :=
    N.toStarSubalgebra.subtype.codRestrict _ (fun a => hn a.property)
  let w := (homChannel (A := M) (B := vnData B) (normalInclusion π)).comp u
  have hi : Function.Injective f := fun _ _ he => Subtype.ext
    (congrArg (fun y : B.toStarSubalgebra => y.val) he)
  have hm (x) : π (u x) ∈ N := by
    refine domain_unit_induction u (fun a => π a ∈ N) ?_ ?_ ?_ h x
    · simp
    · intro a b ha hb
      rw [map_add]
      exact N.add_mem ha hb
    intro c a ha
    rw [map_smul]
    exact N.toStarSubalgebra.smul_mem ha c
  have hu (x) : ∃ y, f y = w x := ⟨⟨_,hm x⟩,rfl⟩
  obtain ⟨v,hv⟩ := lift_channel (M := vnData N) (N := vnData B) f hi w hu
  exact ⟨v,fun x => congrArg Subtype.val (hv x)⟩

variable {G : Type} [DecidableEq G] {D E : Finset G → Type}
  [∀ A, Fintype (D A)] [∀ A, DecidableEq (D A)]
  [∀ A, Fintype (E A)] [∀ A, DecidableEq (E A)]
  (u : ChannelFamily M D) (v : ChannelFamily M E)
  (w : ∀ A B, Channel (fullMatrix (D A × E B)) M)
  (hw : ∀ A B i j, w A B (single i j 1) =
    u.ch A (single i.1 j.1 1) * v.ch B (single i.2 j.2 1))

include hn in
theorem domain_lift_family (h : ∀ A i j, π (u.ch A (single i j 1)) ∈ N) :
    ∃ y : ChannelFamily (vnData N) D,
      (∀ A x, (y.ch A x : N.toStarSubalgebra).val = π (u.ch A x)) ∧
      ∀ {A B C} (d : Disjoint A B) (e : A ∪ B = C), y.split d e = u.split d e := by
  choose y hy using fun A => domain_lift_channel π N hn (u.ch A) (h A)
  have sumVal {J : Type} [Fintype J] (f : J → N.toStarSubalgebra) :
      (∑ i, f i : N.toStarSubalgebra).val = ∑ i, (f i).val := map_sum N.toStarSubalgebra.subtype f _
  let Y : ChannelFamily (vnData N) D := {
    ch := y
    split := u.split
    assoc := u.assoc
    left := by
      intro A B C d e i j
      apply Subtype.ext
      have he := congrArg π (u.left d e i j)
      rw [map_sum] at he
      refine (sumVal (fun k : D B => y C (single (u.split d e (i,k)) (u.split d e (j,k)) 1))).trans ?_
      simpa only [hy] using he
    right := by
      intro A B C d e i j
      apply Subtype.ext
      have he := congrArg π (u.right d e i j)
      rw [map_sum] at he
      refine (sumVal (fun k : D A => y C (single (u.split d e (k,i)) (u.split d e (k,j)) 1))).trans ?_
      simpa only [hy] using he }
  exact ⟨Y,hy,fun _ _ => rfl⟩

include hw in
theorem domain_lift_marginals
    (h : ∀ A X, π (w A A X) ∈ N) :
    (∀ A i j, π (u.ch A (single i j 1)) ∈ N) ∧
    (∀ A i j, π (v.ch A (single i j 1)) ∈ N) := by
  constructor
  · intro A i j
    have he : (∑ k : E A, w A A (single (i,k) (j,k) 1)) = u.ch A (single i j 1) := by
      simp only [hw,← Finset.mul_sum,← map_sum,Matrix.sum_single_one,(v.ch A).unital,mul_one]
    rw [← he,← map_sum]
    exact h _ _
  intro A i j
  have he : (∑ k : D A, w A A (single (k,i) (k,j) 1)) = v.ch A (single i j 1) := by
    simp only [hw,← Finset.sum_mul,← map_sum,Matrix.sum_single_one,(u.ch A).unital,one_mul]
  rw [← he,← map_sum]
  exact h _ _

include hw hn in
theorem domain_lift_joint
    (h : ∀ A X, π (w A A X) ∈ N)
    (y : ChannelFamily (vnData N) D) (z : ChannelFamily (vnData N) E)
    (hy : ∀ A x, (y.ch A x : N.toStarSubalgebra).val = π (u.ch A x))
    (hz : ∀ A x, (z.ch A x : N.toStarSubalgebra).val = π (v.ch A x)) :
    ∃ W : ∀ A B, Channel (fullMatrix (D A × E B)) (vnData N),
      (∀ A B x, (W A B x : N.toStarSubalgebra).val = π (w A B x)) ∧
      ∀ A B i j, W A B (single i j 1) =
        y.ch A (single i.1 j.1 1) * z.ch B (single i.2 j.2 1) := by
  obtain ⟨hu,hv⟩ := domain_lift_marginals π N u v w hw h
  choose W hW using fun A B => domain_lift_channel π N hn (w A B) (by
    intro i j
    rw [hw,map_mul]
    exact N.mul_mem (hu _ _ _) (hv _ _ _))
  refine ⟨W,hW,?_⟩
  intro A B i j
  apply Subtype.ext
  change (W A B _ : N.toStarSubalgebra).val =
    (y.ch A _ : N.toStarSubalgebra).val * (z.ch B _ : N.toStarSubalgebra).val
  rw [hW,hw,map_mul,hy,hz]
end
end Entropy
