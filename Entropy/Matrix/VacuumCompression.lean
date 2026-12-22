import Entropy.Matrix.CenteredExcitations

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H) (p : Set G → H →L[ℂ] H)

theorem bottom_commute {q : H →L[ℂ] H} (hq : q ∈ (⊥ : VonNeumannAlgebra H)) (T : H →L[ℂ] H) :
    T*q = q*T := by
  let L : VonNeumannAlgebra H := {
    toStarSubalgebra := StarSubalgebra.centralizer ℂ {T}
    centralizer_centralizer' := by simp }
  have h : q ∈ StarSubalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H)) :=
    (show (⊥ : VonNeumannAlgebra H) ≤ L from bot_le) hq
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp h T rfl).1

theorem centered_empty {F : Finset G} {c : H →L[ℂ] H} (hc : CenteredWord W Ω F c)
    (he : F = ∅) : c = 1 := by
  cases hc with
  | empty => rfl
  | step => simp at he

variable (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant) (hp : LocalProjection p)
  (h : SiteMotions W Ω V N p) (hΩ : ‖Ω‖ = 1) (hV : V.Infinite)
include hs hp h hΩ hV

theorem vacuum_compression (b : H →L[ℂ] H) (hb : b ∈ sitesJoin W V) :
    p V (b Ω) = ⟪Ω,b Ω⟫_ℂ • Ω := by
  let E := (innerSL ℂ Ω).smulRight Ω
  have hc := centered_contains_orbit W Ω V ⊥ hΩ hs bot_le
    ⟨b,(show sitesJoin W V ≤ ⊥ ⊔ sitesJoin W V from le_sup_right) hb⟩
  have ht : (centeredSpan W Ω V ⊥).topologicalClosure ≤ (p V - E).ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨F,hF,c,hc,q,hq,rfl⟩
      change p V (q (c Ω)) - E (q (c Ω)) = 0
      rw [← ContinuousLinearMap.mul_apply,bottom_commute hq,ContinuousLinearMap.mul_apply,
        ← ContinuousLinearMap.mul_apply E,bottom_commute hq,ContinuousLinearMap.mul_apply]
      apply sub_eq_zero.mpr
      apply congrArg q
      by_cases he : F = ∅
      · rw [centered_empty W Ω hc he]
        simp [E,inner_self_eq_norm_sq_to_K,hΩ,h.vacuum V (Set.Subset.refl _) hV]
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hz : p V (c Ω) = 0 :=
        (centered_excitation W Ω V N p hs hp h hF hc N.one_mem V (Set.Subset.refl _) hV).2 x hx (hF hx)
      have ho : ⟪Ω,c Ω⟫_ℂ = 0 := by
        conv_lhs => lhs; rw [← h.vacuum V (Set.Subset.refl _) hV]
        rw [hp.symm,hz,inner_zero_right]
      change p V (c Ω) = ⟪Ω,c Ω⟫_ℂ • Ω
      rw [hz,ho,zero_smul]
    exact (p V - E).isClosed_ker
  exact sub_eq_zero.mp (show p V (b Ω) - ⟪Ω,b Ω⟫_ℂ • Ω = 0 from ht hc)

theorem multiplicity_gram {a b q r : H →L[ℂ] H} (ha : a ∈ sitesJoin W V)
    (hb : b ∈ sitesJoin W V) (hq : q ∈ N) (hr : r ∈ N)
    (hn : N ≤ (sitesJoin W V).commutant) :
    ⟪q (a Ω),r (b Ω)⟫_ℂ = ⟪a Ω,b Ω⟫_ℂ * ⟪q Ω,r Ω⟫_ℂ := by
  have hq' := mem_commutant_iff.mp (hn hq) a ha
  have hr' := mem_commutant_iff.mp (hn hr) b hb
  have hsa := (sitesJoin W V).toStarSubalgebra.star_mem' ha
  have h₁ : p V (q Ω) = q Ω := by
    rw [← ContinuousLinearMap.mul_apply,(h.multiplicity V (Set.Subset.refl _) hV q hq).eq,
      ContinuousLinearMap.mul_apply,h.vacuum V (Set.Subset.refl _) hV]
  rw [← ContinuousLinearMap.mul_apply q a,← hq',← ContinuousLinearMap.mul_apply r b,← hr',
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_apply (star a) b,
    ← ContinuousLinearMap.mul_apply (star a * b) r,
    mem_commutant_iff.mp (hn hr) _ ((sitesJoin W V).mul_mem hsa hb),ContinuousLinearMap.mul_apply]
  conv_lhs => lhs; rw [← h₁]
  rw [hp.symm,← ContinuousLinearMap.mul_apply (p V) r,
    (h.multiplicity V (Set.Subset.refl _) hV r hr).eq,ContinuousLinearMap.mul_apply,
    vacuum_compression W Ω V N p hs hp h hΩ hV _ ((sitesJoin W V).mul_mem hsa hb),
    map_smul,inner_smul_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

end
end Entropy
