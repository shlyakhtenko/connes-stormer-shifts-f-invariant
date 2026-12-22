import Entropy.Matrix.ChangeRate

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)

variable (v : H)
local notation "Ω₁" => cyclicVector (M := vnData B) ψ
local notation "Ω₂" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ
local notation "η" => tripleVector B ψ φ v


local notation "M" => finiteRows D (Fin 3)
local notation "F" => PiLp 2 (fun _ : Fin 3 => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS))

def HasTripleRate (d : ℝ) : Prop :=
  ∃ W : StandardSubspace F, W.toClosedSubmodule = realOrbit M η ∧
      phaseRate (oneSlot 2 (η 1)) (modularPhase W) d

section Trace
open Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (z : Matrix I I ℂ) (hz : ∀ i k, (star z * z) i k = siteTrace I (single i k 1))

theorem trace_phase_congr (C : VonNeumannAlgebra H) (he : B = C)
    (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (hc' : DenseRange (fun a : C.toStarSubalgebra => a.val v))
    (hs' : ∀ a ∈ C, a v = 0 → a = 0) :
    tracePhase f v B z hz hc hs = tracePhase f v C z hz hc' hs' := by
  subst C
  rfl

omit [Nonempty I] in
theorem product_sum_vectors (a : vnData B) :
    productPositive f v B z a = ∑ i : I × I,
      ⟪productVector f v z i.1 i.2,a.val (productVector f v z i.1 i.2)⟫_ℂ := by
  change productForm f v z a.val = _
  simp only [productForm,LinearMap.sum_apply,Fintype.sum_prod_type]
  rfl

include hz in
theorem product_domination (a : vnData B) :
    ‖a.val v‖^2 ≤ (Fintype.card I : ℝ)^2 * (productPositive f v B z (star a * a)).re := by
  change _ ≤ _ * (productForm f v z (star a.val * a.val)).re
  rw [trace_energy_form f v z hz,Complex.ofReal_re]
  exact trace_dominates f v a.val

variable [Nontrivial H] {A C : VonNeumannAlgebra H} [Fintype J] [DecidableEq J] [Nonempty J] {N : VonNeumannAlgebra H}
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem trace_triple_rate (hf : representsFactor A f)
    (hj : representsFactor (A ⊔ N) j) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)
    (hm : A ⊔ N ≤ C.commutant)
    (a : Matrix I I ℂ) (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ i k, (star a * a) i k = siteTrace I (single i k 1))
    (hw : ∀ i k, (star w * w) i k = siteTrace (I × J) (single i k 1))
    (hc : DenseRange (fun b : (A ⊔ N ⊔ C).toStarSubalgebra => b.val v))
    (hs : ∀ b ∈ A ⊔ N ⊔ C, b v = 0 → b = 0) :
    HasTripleRate (A ⊔ N ⊔ C) (productPositive f v (A ⊔ N ⊔ C) a)
      (productPositive j v (A ⊔ N ⊔ C) w) v
      (siteDivergence j v (A ⊔ N ⊔ C) - siteDivergence f v (A ⊔ (N ⊔ C))) := by
  obtain ⟨X,hx,_,hr⟩ := trace_quotient_reference_rate f v j hf hj hv h hm a w ha hw hc hs
  refine triple_rate_of_domination _ _ _ v
    (fun i : I × I => productVector f v a i.1 i.2)
    (fun i : (I × J) × (I × J) => productVector j v w i.1 i.2)
    (product_sum_vectors _ v f a) (product_sum_vectors _ v j w) hc hs _ _
    (product_domination _ v f a ha) (product_domination _ v j w hw)
    (traceStandard f v _ a ha hc hs) rfl (traceStandard j v _ w hw hc hs) rfl X ?_ _ hr
  intro t
  rw [hx]
  unfold phaseQuotient
  rw [← trace_phase_congr (A ⊔ N ⊔ C) v f a ha _ (sup_assoc A N C) hc hs]
  rfl
end Trace
end
end Entropy
