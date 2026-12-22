import Entropy.Matrix.StandardSites

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace TensorProduct
noncomputable section
set_option maxHeartbeats 900000
variable {G H J : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H) (L D : J → H →L[ℂ] H) (S : Set G → Set J)

theorem standard_tail_orbit (h : StandardOnSites W Ω V N L D S) (hΩ : ‖Ω‖ = 1)
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant) (hn : N ≤ (sitesJoin W V).commutant)
    (hd : DenseRange (fun a : (N ⊔ sitesJoin W V).toStarSubalgebra => a.val Ω))
    (A : Set G) (ha : A ⊆ V) (hi : A.Infinite) :
    mirrorSpace L D (S A) = vectorOrbit (N ⊔ sitesJoin W (V \ A)) Ω := by
  obtain ⟨U,hu,_,_,he⟩ := h
  let P := mirrorProjection L D (S A)
  let B := N ⊔ sitesJoin W (V \ A)
  have act (F : Finset G) (hf : ↑F ⊆ V) (b : H →L[ℂ] H) (hb : CenteredWord W Ω F b)
      (q : H →L[ℂ] H) (hq : q ∈ N) :
      (Disjoint (↑F : Set G) A → P (q (b Ω)) = q (b Ω)) ∧
      (∀ x ∈ F, x ∈ A → P (q (b Ω)) = 0) := by
    have e := he F hf ⟨b,sitesJoin_mono W hf (centered_inside W Ω hb)⟩ hb
      (orbitVector N Ω ⟨q,hq⟩) A ha hi
    rw [hu] at e
    exact e
  apply le_antisymm
  · have hl : centeredSpan W Ω V N ≤ (vectorOrbit B Ω).comap P.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨F,hf,b,hb,q,hq,rfl⟩
      change P (q (b Ω)) ∈ vectorOrbit B Ω
      by_cases e : Disjoint (↑F : Set G) A
      · rw [(act F hf b hb q hq).1 e]
        have ht : ↑F ⊆ V \ A := fun x hx => ⟨hf hx,Set.disjoint_left.mp e hx⟩
        have hm : q * b ∈ B := B.mul_mem (le_sup_left (a := N) (b := sitesJoin W (V \ A)) hq)
          (le_sup_right (a := N) (sitesJoin_mono W ht (centered_inside W Ω hb)))
        exact (orbitVector B Ω ⟨_,hm⟩).property
      obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp e
      rw [(act F hf b hb q hq).2 x hx hx']
      exact Submodule.zero_mem _
    intro v hv
    have e : P v = v := Submodule.starProjection_eq_self_iff.mpr hv
    rw [← e]
    exact closure_minimal (show (centeredSpan W Ω V N : Set H) ⊆
      P ⁻¹' (vectorOrbit B Ω : Set H) from hl)
      ((Submodule.isClosed_topologicalClosure _).preimage P.continuous)
      (centered_dense W Ω V N hΩ hs hn hd v)
  have hl : centeredSpan W Ω (V \ A) N ≤ mirrorSpace L D (S A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,hf,b,hb,q,hq,rfl⟩
    apply Submodule.starProjection_eq_self_iff.mp
    exact (act F (fun _ hx => (hf hx).1) b hb q hq).1
      (Set.disjoint_left.mpr fun _ hx => (hf hx).2)
  apply Submodule.topologicalClosure_minimal _ _ (mirror_closed L D (S A))
  rintro _ ⟨a,rfl⟩
  exact Submodule.topologicalClosure_minimal _ hl (mirror_closed L D (S A))
    (centered_contains_orbit W Ω (V \ A) N hΩ hs
      (hn.trans (vn_commute_mono (sitesJoin_mono W Set.diff_subset))) a)
end
end Entropy
