import Entropy.Matrix.PairAction
namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H K α : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem generated_transport (P : α → H →L[ℂ] H) (Q : α → K →L[ℂ] K)
    (L : H →L[ℂ] K) (J : K →L[ℂ] H)
    (hL : ∀ y, L (J y) = y)
    (hp : ∀ a, ∃ b, star (P a) = P b)
    (hl : ∀ a x, L (P a x) = Q a (L x))
    (hj : ∀ a y, P a (J y) = J (Q a y))
    {X : H →L[ℂ] H} (hx : X ∈ generatedVN (Set.range P)) (x : H) :
    L (X x) = L (X (J (L x))) := by
  have hm : J.comp L ∈ operatorsCommutant (Set.range P) := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    have hh (a : α) : P a * J.comp L = J.comp L * P a := by
      apply ContinuousLinearMap.ext
      intro u
      exact (hj a (L u)).trans (congrArg J (hl a u).symm)
    rintro _ ⟨a,rfl⟩
    obtain ⟨c,hc⟩ := hp a
    exact ⟨hh a,by rw [hc]; exact hh c⟩
  have he := congrArg (fun A : H →L[ℂ] H => L (A x)) (mem_commutant_iff.mp hx _ hm)
  change L (J (L (X x))) = L (X (J (L x))) at he
  rwa [hL] at he

theorem generated_compression (P : α → H →L[ℂ] H) (Q : α → K →L[ℂ] K)
    (L : H →L[ℂ] K) (J : K →L[ℂ] H)
    (hL : ∀ y, L (J y) = y)
    (hp : ∀ a, ∃ b, star (P a) = P b)
    (hl : ∀ a x, L (P a x) = Q a (L x))
    (hj : ∀ a y, P a (J y) = J (Q a y))
    {X : H →L[ℂ] H} (hx : X ∈ generatedVN (Set.range P)) :
    L.comp (X.comp J) ∈ generatedVN (Set.range Q) := by
  apply mem_commutant_iff.mpr
  intro b hb
  have h (a : α) : P a * J.comp (b.comp L) = J.comp (b.comp L) * P a := by
    apply ContinuousLinearMap.ext
    intro x
    change P a (J (b (L x))) = J (b (L (P a x)))
    rw [hj,hl,← ContinuousLinearMap.mul_apply,
      ← mem_commutant_iff.mp (subset_generatedVN _ (Set.mem_range_self (f := Q) a)) b hb]
    rfl
  have hm : J.comp (b.comp L) ∈ operatorsCommutant (Set.range P) := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨c,hc⟩ := hp a
    exact ⟨h a,by rw [hc]; exact h c⟩
  have he := mem_commutant_iff.mp hx _ hm
  apply ContinuousLinearMap.ext
  intro y
  have hh := congrArg (fun A : H →L[ℂ] H => L (A (J y))) he
  change L (J (b (L (X (J y))))) = L (X (J (b (L (J y))))) at hh
  simpa only [hL] using hh

open scoped ComplexOrder
attribute [local instance] vpGroup vpSpace
theorem generated_pair_action {ι : Type} [Fintype ι] (B : VonNeumannAlgebra H)
    (ψ : (vnData B).carrier →ₚ[ℂ] ℂ) (w : ι → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, inner ℂ (w i) (a.val (w i)))
    (P : vnData B → K →L[ℂ] K)
    (L : K →L[ℂ] WithLp 2 (H × ψ.GNS)) (J : WithLp 2 (H × ψ.GNS) →L[ℂ] K)
    (hL : ∀ y, L (J y) = y)
    (hp : ∀ a, star (P a) = P (star a))
    (hl : ∀ a x, L (P a x) = pairAction B ψ a (L x))
    (hj : ∀ a y, P a (J y) = J (pairAction B ψ a y))
    {X : K →L[ℂ] K} (hx : X ∈ generatedVN (Set.range P)) :
    ∃ a : vnData B, ∀ x, L (X x) = pairAction B ψ a (L x) := by
  have hs : ∀ a, ∃ b, star (P a) = P b := fun a => ⟨_,hp a⟩
  obtain ⟨a,ha⟩ := pair_action_surjective B ψ w hw
    (generated_compression P _ L J hL hs hl hj hx)
  exact ⟨a,fun x => (generated_transport P _ L J hL hs hl hj hx x).trans
    (DFunLike.congr_fun ha (L x))⟩
end
end Entropy
