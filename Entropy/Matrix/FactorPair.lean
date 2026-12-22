import Entropy.Matrix.FiniteOrbit

namespace Entropy
open VonNeumannAlgebra WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)
  (hf : ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
local notation "V" => PiLp 2 (fun _ : Bool => H)

include hf in
theorem factor_pair (D : Submodule ℂ V) [D.HasOrthogonalProjection]
    (hs : ∀ a, a ∈ M ∨ a ∈ M.commutant → Set.MapsTo (amplify a) (D : Set V) (D : Set V))
    (a : H →L[ℂ] H) (v : V) (hv : v ∈ D) : amplify a v ∈ D := by
  have hp (b) (hb : b ∈ M ∨ b ∈ M.commutant) (w : V) :
      D.starProjection (amplify b w) = amplify b (D.starProjection w) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hs _ hb (Submodule.starProjection_apply_mem _ w)
    intro z hz
    rw [← map_sub,amplify_inner]
    exact Submodule.starProjection_inner_eq_zero _ _ (hs _
      (hb.imp M.toStarSubalgebra.star_mem' M.commutant.toStarSubalgebra.star_mem') hz)
  let e (i j : Bool) := (PiLp.proj 2 (fun _ : Bool => H) i).comp
    (D.starProjection.comp (oneSlot j))
  have he (i j : Bool) (b) (hb : b ∈ M ∨ b ∈ M.commutant) : b * e i j = e i j * b := by
    apply ContinuousLinearMap.ext
    intro x
    change b (D.starProjection (oneSlot j x) i) = D.starProjection (oneSlot j (b x)) i
    rw [slot_amplify,hp _ hb]
    rfl
  have ha (i j : Bool) : a * e i j = e i j * a := by
    have hm : e i j ∈ M.commutant.commutant := mem_commutant_iff.mpr
      (fun b hb => he i j b (.inr hb))
    rw [commutant_commutant] at hm
    obtain ⟨c,hc⟩ := hf _ hm (mem_commutant_iff.mpr (fun b hb => he i j b (.inl hb)))
    rw [hc,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  have h : amplify a (D.starProjection v) = D.starProjection (amplify a v) := by
    rw [← slot_sum v,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← slot_amplify]
    ext i
    exact congrArg (fun b : H →L[ℂ] H => b (v j)) (ha i j)
  rw [Submodule.starProjection_eq_self_iff.mpr hv] at h
  exact Submodule.starProjection_eq_self_iff.mp h.symm

end
end Entropy
