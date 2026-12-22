import Entropy.Matrix.CouplingSiteField
import Entropy.Matrix.TestNonvanishing
namespace Entropy
open MeasureTheory Filter VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {G L : Type} [Countable G]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

def uniformExterior (f : ℕ → G) (η ξ : L)
    (localOp : ℕ → (L →L[ℂ] L) → Prop) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
    ∀ (Q : G → L →L[ℂ] L) (hc : ∀ a b, Commute (Q a) (Q b)),
      (∀ a v w, ⟪Q a v,w⟫_ℂ = ⟪v,Q a w⟫_ℂ) →
      (∀ a v, Q a (Q a v) = Q a v) →
      (∀ n, ∀ a ∉ initialSites f n, ∀ z, localOp n z → Commute z (Q a)) →
      ∀ μ ν : Measure (Set G),
      (∀ A, μ (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A η‖ ^ 2)) →
      (∀ A, ν (inclusionEvent A) = ENNReal.ofReal (‖projFamilyProd Q hc A ξ‖ ^ 2)) →
      ∀ n, tailTests (initialSites f n) μ ν (ε n)

theorem contraction_exterior (f : ℕ → G) (η ξ : L)
    (localOp : ℕ → (L →L[ℂ] L) → Prop)
    (he : ‖η‖ = 1) (hx : ‖ξ‖ = 1)
    (T : ℕ → L →L[ℂ] L) (hb : ∀ n, ‖T n‖ ≤ 1) (hl : ∀ n, localOp n (T n))
    (ht : Tendsto (fun n => T n ξ) atTop (nhds η)) : uniformExterior f η ξ localOp := by
  have h₂ := adjoint_on_unit_limit T hb he hx ht
  let t := fun n => ‖η - T n ξ‖ + ‖(T n).adjoint η - ξ‖ + 1/((n : ℝ)+1)
  have ht0 : Tendsto t atTop (nhds 0) := by
    simpa [t] using (((tendsto_const_nhds (x := η)).sub ht).norm.add
      (h₂.sub (tendsto_const_nhds (x := ξ))).norm).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => 2*t n,by simpa using ht0.const_mul (2 : ℝ),?_⟩
  intro Q hc hs hi hcomm μ ν hμ hν n
  apply spectral_tail_test Q hc hs hi η ξ he hx μ ν hμ hν _ (T n) (fun a ha => hcomm n a ha _ (hl n))
  · unfold t
    positivity
  · unfold t
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  unfold t
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)

variable {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem coupled_exterior (f : ℕ → G)
    (M : VonNeumannAlgebra H) (ξ : H) (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ω : L)
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (x : M.toStarSubalgebra) {t : ℝ} (ht : 0 < t)
    (hx : stateEigen M ξ t x.val) (hne : x.val ξ ≠ 0)
    (D : VonNeumannAlgebra K) (η : K)
    (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer D η).toStarSubalgebra)
    (Z : G → VonNeumannAlgebra K)
    (ρ : (stateCentralizer D η).toStarSubalgebra → L →L[ℂ] L)
    (hz : ∀ x y, x ≠ y → Z x ≤ (Z y).commutant)
    (hcomm : ∀ x y, Commute (π x) (ρ y))
    (hm : ∀ x y, ρ (x*y) = ρ y * ρ x) (hstar : ∀ x, ρ (star x) = star (ρ x))
    (hn : ∀ x, ‖ρ x‖ ≤ ‖x‖)
    (hv : ∀ a, π (centralElement M ξ a) Ω = ρ (θ a) Ω)
    (hθ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val) (hcyc : oppositeCyclic D η)
    (ha : ∀ u ∈ stateCentralizer D η, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∃ y ∈ sitesJoin Z (initialSites f n), y ∈ stateCentralizer D η ∧ ‖(u-y) η‖ < ε)
    (U : L →L[ℂ] L) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (hs : ∃ u : M.toStarSubalgebra, u.val ∈ unitary (H →L[ℂ] H) ∧
      u.val ∈ stateCentralizer M ξ ∧ U (π x Ω) = π (u*x*star u) Ω) :
    let v := (‖π x Ω‖ : ℂ)⁻¹ • π x Ω
    uniformExterior f (U v) v (fun n => awayFrom (testLeft M ξ D η θ Z π)
      (testRight M ξ D η θ Z ρ) LocalTest.support (initialSites f n)) := by
  intro v
  obtain ⟨u,h₁,h₂,h₃⟩ := hs
  obtain ⟨B,hb,hmono,hap,hlocal⟩ := test_contractions M ξ D η θ Z π ρ Ω hz hcomm hm hstar
    hn hv hθ hcyc f ha
  obtain ⟨T,hT,hl,ht'⟩ := coupled_conjugation M ξ π Ω hφ x u ht hx h₁ h₂ B hb hmono (hap _ h₂)
    (fun n => awayFrom (testLeft M ξ D η θ Z π) (testRight M ξ D η θ Z ρ) LocalTest.support
      (initialSites f n)) (by
        intro n a h ha'
        obtain ⟨b,hb',hc',hv',hl⟩ := hlocal n a h ha'
        exact ⟨b,hb',hc' x,hv',hl⟩)
  have hv' : ‖v‖ = 1 := by
    have hpos : ‖π x Ω‖ ≠ 0 := by rw [coupled_orbit_norm M ξ π Ω hφ]; exact norm_ne_zero_iff.mpr hne
    simp [v,norm_smul,hpos]
  rw [← h₃] at ht'
  exact contraction_exterior f (U v) v _ ((hu v).trans hv') hv' T hT hl
    (by simpa only [v,map_smul] using ht'.const_smul (‖π x Ω‖ : ℂ)⁻¹)
end
end Entropy
