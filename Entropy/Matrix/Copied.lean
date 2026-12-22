import Entropy.Matrix.Tests
import Entropy.Channel.Normalization

namespace Entropy
open Matrix Filter Topology
noncomputable section

theorem graph_entropy {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (q : J → I) (p : J → ℝ) (ρ : Density (I × J))
    (h : ρ.matrix = diagonal (fun x => if x.1 = q x.2 then (p x.2 : ℂ) else 0)) :
    vonEntropy ρ = spectralSum p := by
  let w : I × J → ℝ := fun x => if x.1 = q x.2 then p x.2 else 0
  rw [entropy_of_charpoly ρ w (by rw [h]; simp [w,apply_ite])]
  unfold spectralSum
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (q j)]
  · simp [w]
  · intro i _ hi
    simp [w,hi]
  · simp

variable {ι : Type} [DecidableEq ι]
local notation "D" => Finset (FreeGroup ι)

omit [DecidableEq ι] in
theorem determined_conditional {K : D → D → ℝ} {c : D → ℝ}
    (hc : Conditional K c) (he : ∀ A B, B ⊆ A → K A B = K A ∅) :
    c = fun _ => 0 := by
  funext B
  refine tendsto_nhds_unique (hc B) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop B] with A hA
  simp only [he A B hA,sub_self]

variable [Fintype ι]

theorem f_zero : Entropy.f (ι := ι) (fun _ => 0) = 0 := by
  letI : Nonempty {A : D // Rooted A} := ⟨⟨_,ball_rooted 0⟩⟩
  simp [Entropy.f,F]

theorem commutative_recovery (h c : D → ℝ) (hc : c = fun _ => 0) :
    leftRightValue h c h c = some (Entropy.f (ι := ι) h) := by
  rw [leftRight_commutative,hc]
  simp [channelValue,f_zero]

variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [DecidableEq ι] [Fintype ι] in
theorem label_entropy {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] (s : ModularModel M H)
    (u : Channel (fullMatrix I) M) (v : Channel (fullMatrix J) M)
    (a : I → M) (b : J → M) (q : J → I) (p : J → ℝ)
    (hu : ∀ i j, u (single i j 1) = if i = j then a i else 0)
    (hv : ∀ i j, v (single i j 1) = if i = j then b i else 0)
    (hr : ∀ j, s.J (s.act (star (b j)) s.ξ) = s.act (b j) s.ξ)
    (hm : ∀ i j, a i * b j = if i = q j then b j else 0)
    (hp : ∀ j, inner ℂ s.ξ (s.act (b j) s.ξ) = (p j : ℂ)) :
    vonEntropy (jointDensity (modularPair s) u v) = spectralSum p := by
  apply graph_entropy q
  ext ⟨i,j⟩ ⟨k,l⟩
  change (modularPair s).form (u (single k i 1)) (v (single j l 1)) = _
  rw [hu,hv,diagonal_apply]
  by_cases hi : k = i
  · subst k
    by_cases hj : j = l
    · subst l
      simp only [if_true,modular_formula,hr,← s.mul,hm]
      split <;> simp [hp]
    · simp [hj]
  · simp [hi,Ne.symm hi]

theorem copied_label_recovery
    {δ : D → Type} [∀ A, Fintype (δ A)] [∀ A, DecidableEq (δ A)] [∀ A, Nonempty (δ A)]
    (s : ModularModel M H) (u : ∀ A, Channel (fullMatrix (δ A)) M)
    (a : ∀ A, δ A → M) (p : ∀ A, δ A → ℝ)
    (hu : ∀ A i j, u A (single i j 1) = if i = j then a A i else 0)
    (hr : ∀ A j, s.J (s.act (star (a A j)) s.ξ) = s.act (a A j) s.ξ)
    (hm : ∀ A B, A ⊆ B → ∃ q : δ B → δ A, ∀ i j,
      a A i * a B j = if i = q j then a B j else 0)
    (hp : ∀ A j, inner ℂ s.ξ (s.act (a A j) s.ξ) = (p A j : ℂ))
    (K : D → D → ℝ) (h c : D → ℝ)
    (hj : ∀ A B, K B A = vonEntropy (jointDensity (modularPair s) (u A) (u B)))
    (hh : ∀ A, K A ∅ = h A) (hc : Conditional K c) :
    h = (fun A => spectralSum (p A)) ∧ c = (fun _ => 0) ∧
      leftRightValue h c h c = some (f (ι := ι) (fun A => spectralSum (p A))) := by
  have he (B A : D) (hAB : A ⊆ B) : K B A = spectralSum (p B) := by
    obtain ⟨q,hq⟩ := hm A B hAB
    exact (hj A B).trans (label_entropy s _ _ _ _ q _ (hu A) (hu B) (hr B) hq (hp B))
  have hz := determined_conditional hc (fun B A hab =>
    (he B A hab).trans (he B ∅ (Finset.empty_subset _)).symm)
  have hs : h = fun A => spectralSum (p A) :=
    funext fun A => (hh A).symm.trans (he A ∅ (Finset.empty_subset _))
  exact ⟨hs,hz,(commutative_recovery h c hz).trans (by rw [hs])⟩

end
end Entropy
