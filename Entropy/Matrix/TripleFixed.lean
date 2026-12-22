import Entropy.Matrix.TripleCyclic
import Entropy.Matrix.TripleSeparating
import Entropy.Matrix.FiniteRowFixed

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
local notation "p" => cyclicVector (M := vnData B) ψ
local notation "q" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ
local notation "η" => tripleVector B ψ φ v


def siteSelector : T →L[ℂ] T :=
  firstColumn.comp (secondColumn.comp ((sndL 2 ℂ H ψ.GNS).comp (fstL 2 ℂ E φ.GNS)))

theorem site_selector_apply (x : T) :
    siteSelector B ψ φ x = toLp 2 (toLp 2 (0,x.ofLp.1.ofLp.2),0) := rfl

theorem site_selector_selfadjoint : IsSelfAdjoint (siteSelector B ψ φ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪siteSelector B ψ φ x,y⟫_ℂ = ⟪x,siteSelector B ψ φ y⟫_ℂ
  rw [site_selector_apply,site_selector_apply,prod_inner_apply,prod_inner_apply]
  simp only [inner_zero_left,add_zero]
  rw [prod_inner_apply,prod_inner_apply]
  simp

theorem site_selector_mem : siteSelector B ψ φ ∈ (D).commutant := by
  have hm : siteSelector B ψ φ ∈ operatorsCommutant (Set.range (tripleAction B ψ φ)) := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    have hh (a : vnData B) : tripleAction B ψ φ a * siteSelector B ψ φ =
        siteSelector B ψ φ * tripleAction B ψ φ a := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        site_selector_apply,site_selector_apply,triple_fst,pair_snd,triple_apply,ofLp_toLp,
        pair_apply,ofLp_toLp,map_zero,map_zero]
    rintro _ ⟨a,rfl⟩
    exact ⟨hh a,by rw [triple_action_star]; exact hh _⟩
  exact mem_commutant_iff.mpr fun _ hx => (mem_commutant_iff.mp hx _ hm).symm

theorem triple_site_fixed [Nontrivial H]
    (hc : DenseRange (fun a : (finiteRows D (Fin 3)).toStarSubalgebra => a.val η))
    (hs : ∀ X ∈ finiteRows D (Fin 3), X η = 0 → X = 0) (t : ℝ) :
    modularPhase (orbitStandard (finiteRows D (Fin 3)) η hc hs) t (oneSlot 1 (η 1)) =
      oneSlot 1 (η 1) := by
  refine modular_row_fixed D η hc hs 1 _ (site_selector_mem B ψ φ)
    (site_selector_selfadjoint B ψ φ) ?_ t
  intro k
  rw [site_selector_apply]
  fin_cases k <;> rfl
end
end Entropy
