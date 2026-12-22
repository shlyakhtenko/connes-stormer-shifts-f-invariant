import Entropy.Tree.Rise

/-! Nielsen generation for finite free bases, by minimizing over elementary moves. -/
namespace Entropy
open FreeGroup Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
theorem letter_ne_inverse (i j : ι) : of i ≠ (of j)⁻¹ := by
  intro he
  have h := congrArg toWord he
  simp [toWord_of,toWord_inv,invRev] at h

omit [Fintype ι] in
theorem correct_signs (b : FBasis ι) (σ : Equiv.Perm ι)
    (hs : ∀ i, b (of (σ i)) = of i ∨ b (of (σ i)) = (of i)⁻¹) (s : Finset ι) :
    ∃ c, BasisPath b c ∧ (∀ i ∈ s, c (of (σ i)) = of i) ∧
      ∀ i ∉ s, c (of (σ i)) = b (of (σ i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨b,.refl _,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc,h₁,h₂⟩ := ih
    have hex : ∃ d, BasisPath c d ∧ d (of (σ i)) = of i ∧
        ∀ j, j ≠ i → d (of (σ j)) = c (of (σ j)) := by
      rcases hs i with h | h
      · exact ⟨c,.refl _,(h₂ i hi).trans h,fun _ _ => rfl⟩
      refine ⟨_,flip_path c (σ i),?_,?_⟩
      · simp [flipGen,flipHom,h₂ i hi,h]
      · intro j hj
        simp [flipGen,flipHom,hj]
    obtain ⟨d,hd,he,hf⟩ := hex
    refine ⟨d,.trans hc hd,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact he
      · exact (hf j (fun e => hi (e ▸ h))).trans (h₁ j h)
    · intro j hj
      simp only [mem_insert,not_or] at hj
      exact (hf j hj.1).trans (h₂ j hj.2)

theorem signed_path (b : FBasis ι) (hs : ∀ i, Signed b (of i)) :
    BasisPath b (MulEquiv.refl _) := by
  unfold Signed at hs
  choose f hf using hs
  have inj : Function.Injective f := by
    intro i j e
    have h := hf i
    rw [e] at h
    rcases h with h | h <;> rcases hf j with k | k <;> rw [h] at k
    · exact of_injective k
    · exact (letter_ne_inverse i j k).elim
    · exact (letter_ne_inverse j i k.symm).elim
    · exact of_injective (inv_injective k)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  obtain ⟨c,hc,he,_⟩ := correct_signs b σ hf univ
  refine hc.trans (.perm σ ?_)
  funext i
  change Equiv.mulLeft (of i) = Equiv.mulLeft (c (of (σ i)))
  rw [he i (mem_univ i)]

theorem nielsen (b : FBasis ι) : BasisPath b (MulEquiv.refl _) := by
  letI : LinearOrder (ι × Bool) :=
    LinearOrder.lift' (Fintype.equivFin (ι × Bool)) (Fintype.equivFin _).injective
  obtain ⟨c,hc,hm⟩ := minimum_exists b
  exact hc.trans (signed_path c (signed_standard hm))

theorem f_basis_independent (b : FBasis ι) {a : Finset (FreeGroup ι) → ℝ}
    (ha : Submodular a) (hi : ∀ g U, a (U.map (Equiv.mulLeft g).toEmbedding) = a U) :
    basisInf (basisShift b) 1 a = f a :=
  (basisPath_eq (nielsen b) ha hi).symm.trans (basisInf_shift a)

open Filter Topology
local notation "G" => FreeGroup ι

/-- Lemma 2.1. The two copies may be enlarged separately. -/
theorem tree_lemma {a : Finset (FreeGroup ι) → ℝ}
    {L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ}
    (ha : Submodular a) (hz : a ∅ = 0)
    (hi : ∀ g U, a (U.map (Equiv.mulLeft g).toEmbedding) = a U)
    (hl : Submodular L) (hj : ∀ i U, L (U.map (both i).toEmbedding) = L U) :
    (∀ A B : Finset G, CayleyConnected A → CayleyConnected B → A ⊆ B →
      F shift a B ≤ F shift a A ∧ ∀ V : Finset G,
      F both L (B.disjSum V) ≤ F both L (A.disjSum V) ∧
      F both L (V.disjSum B) ≤ F both L (V.disjSum A)) ∧
    Tendsto (fun n => (F shift a (ball ι n) : EReal)) atTop (𝓝 (f a)) ∧
    f a ≤ (a {1} : EReal) ∧ ∀ b : FBasis ι, basisInf (basisShift b) 1 a = f a := by
  have hs (i : ι) (U : Finset G) : a (U.map (shift i).toEmbedding) = a U := hi (of i) U
  refine ⟨?_,ball_limit ha hs,f_le_singleton ha hs hz,fun b => f_basis_independent b ha hi⟩
  intro A B hA hB hAB
  exact ⟨connected_antitone ha hs hA hB hAB,fun V =>
    ⟨connected_left hl hj V hA hB hAB,connected_right hl hj V hA hB hAB⟩⟩

end
end Entropy
