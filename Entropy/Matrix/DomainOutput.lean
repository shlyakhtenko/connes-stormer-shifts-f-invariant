import Entropy.Matrix.DomainRealize
import Entropy.Matrix.DomainRecovery
namespace Entropy
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
attribute [local instance] vpGroup vpSpace
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]
  {M : AlgebraData} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] (i : ι)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (τ : M →L[ℂ] ℂ) (q : VectorPairing M K)
  (y : ChannelFamily M (fun A : Finset (FreeGroup ι) => Config A I))
  (π : domainBase M →⋆ₐ[ℂ] (H →L[ℂ] H)) {N : VonNeumannAlgebra H}
  (s : FaithfulNormalState N)
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

theorem domain_output (hr : 1 < Fintype.card ι) (h₁ : τ 1 = 1)
    (hq : ∀ a b, q.form a b = τ (a*b)) (hy : domainExhausts q y.ch)
    (hb₀ : matrixSiteEntropy q (y.ch ∅) = 0)
    (hb : f (fun A => matrixSiteEntropy q (y.ch A)) ≠ ⊥)
    (hbot : f (fun A => sInf (matrixTestValues q (y.ch A))) = ⊥)
    (β : G →* (vnData N ≃⋆ₐ[ℂ] vnData N))
    (Y : ChannelFamily (vnData N) (fun A : D => Config A I))
    (Z : ChannelFamily (vnData N) (fun A : D => Config A Bool))
    (W : ∀ A B : D, Channel (fullMatrix (Config A I × Config B Bool)) (vnData N))
    (hπ : ∀ (x : N.toStarSubalgebra) a, x.val = π a → s.ρ x = domainIntegral τ a)
    (ht : ∀ a b, s.ρ (a*b) = s.ρ (b*a)) (hi : ∀ g a, s.ρ (β g a) = s.ρ a)
    (hY : ∀ A x, (Y.ch A x : N.toStarSubalgebra).val = π ((domainY y).ch A x))
    (hZ : ∀ A x, (Z.ch A x : N.toStarSubalgebra).val = π ((domainZ i α).ch A x))
    (ty : ∀ g, Translates Y (Equiv.mulLeft g) (β g))
    (tz : ∀ g, Translates Z (Equiv.mulLeft g) (β g))
    (hW : ∀ A B a b, W A B (single a b 1) =
      Y.ch A (single a.1 b.1 1) * Z.ch B (single a.2 b.2 1))
    (hg : domainExhausts (modularPair s.model) (fun A => W A A)) :
    domainFailure (modularPair s.model) (concretePredual N) β := by
  let p := modularPair s.model
  let d := fun A => orbitBlock (domainShift i α) (domainBits i α) A
  let m := fun A w => domainLaw.real (wordEvent (domainCoordinate i) A w)
  have he (A) (w : Config A Bool) :
      (Z.ch A (single w w 1) : N.toStarSubalgebra).val = π ((d A).atom w) := by
    rw [hZ]
    change π (labelChannel (d A) (single w w 1)) = _
    rw [label_single,if_pos rfl]
  have hp (A) (w : Config A Bool) : s.ρ (Z.ch A (single w w 1)) = (m A w : ℂ) := by
    rw [hπ _ _ (he A w)]
    have hh := domain_orbit_integral i α τ A w 1
    rw [map_one,one_mul,h₁,one_mul] at hh
    exact hh
  have hl (A) := domain_recovery s ht (Z.ch A) π (d A) (hZ A) (m A) (hp A)
  have hz (A) := (hl A).1
  have hj (A B) (a : Matrix (Config A I) (Config A I) ℂ) (b : Matrix (Config B I) (Config B I) ℂ) :
      (Y.ch A a * Y.ch B b : N.toStarSubalgebra).val =
      π (domainConst M (y.ch A a * y.ch B b)) := by
    change (Y.ch A a : N.toStarSubalgebra).val * (Y.ch B b : N.toStarSubalgebra).val = _
    rw [hY,hY,map_mul,map_mul]
    rfl
  have hj' (A B j k l o) : p.form (Y.ch A (single j k 1)) (Y.ch B (single l o 1)) =
      q.form (y.ch A (single j k 1)) (y.ch B (single l o 1)) := by
    rw [state_trace_pair s ht,hπ _ _ (hj A B _ _),domain_integral_const,hq]
  have hfact (x : vnData N) (a : M) (ha : (x : N.toStarSubalgebra).val = π (domainConst M a))
      (F) (j k : Config F Bool) : s.ρ (x * Z.ch F (single j k 1)) =
        s.ρ x * s.ρ (Z.ch F (single j k 1)) := by
    by_cases h : j = k
    · subst k
      have hx : (x * Z.ch F (single j j 1) : N.toStarSubalgebra).val =
          π (domainConst M a * (d F).atom j) := by
        change (x : N.toStarSubalgebra).val * (Z.ch F (single j j 1) : N.toStarSubalgebra).val = _
        rw [ha,he,map_mul]
      rw [hπ _ _ hx,hπ _ _ ha,domain_integral_const,hp]
      exact domain_orbit_integral i α τ F j a
    rw [hz F j k h,mul_zero,map_zero,mul_zero]
  have hcopy (A) := domain_site_copy s (Y.ch A) q (y.ch A) (hj' A A)
  have hind (A F) : matrixSiteEntropy p (W A F) =
      matrixSiteEntropy p (Y.ch A) + matrixSiteEntropy p (Z.ch F) := by
    apply domain_independent p _ _ _ (hW A F)
    intro j k l o
    simp only [p,state_trace_pair s ht,mul_one]
    exact hfact _ (y.ch A (single j k 1)) (hY A _) F l o
  have hcond := domain_conditional_transfer p q y Y Z W hW hg hy hz hj' (by
    intro V A j k l o a b
    simp only [p,state_trace_pair s ht,mul_one,← mul_assoc]
    exact hfact _ _ (hj V A _ _) A a b) (by
      intro A
      rw [hind,hcopy])
  letI : Nontrivial (vnData N).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg s.ρ h
    rw [s.unit,map_zero] at e
    exact one_ne_zero e⟩⟩
  letI : Subsingleton (Config (∅ : D) I) := ⟨fun _ _ => funext fun j => False.elim (notMem_empty _ j.property)⟩
  letI : Subsingleton (Config (∅ : D) Bool) := ⟨fun _ _ => funext fun j => False.elim (notMem_empty _ j.property)⟩
  refine domain_every_generator p (concretePredual N) β i hr (modular_symmetry s.model)
    (modular_normal s.model _ s.model_normal) ?_ Y Z W hW ty tz hg hz (fun F => (hl F).2.2)
    ?_ ((hcopy ∅).trans hb₀) ?_ ?_
  · intro g a b
    rw [state_trace_pair s ht,state_trace_pair s ht,← map_mul,hi]
  · intro A F
    rw [hind,(hl F).2.1,← domain_word_entropy i F]
  · rw [funext hcopy]; exact hb
  rw [funext hcond]; exact hbot
end
end Entropy
