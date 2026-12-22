import Entropy.Matrix.ModularFixed
import Entropy.Matrix.FiniteRowComparison
import Entropy.Matrix.BoundedModularInvariance

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [DecidableEq ι] (B : VonNeumannAlgebra H)
local notation "E" => PiLp 2 (fun _ : ι => H)
variable (u : PiLp 2 (fun _ : ι => H))

theorem modular_row_fixed [Nontrivial H] [Nonempty ι]
    (hc : DenseRange (fun a : (finiteRows B ι).toStarSubalgebra => a.val u))
    (hs : ∀ X ∈ finiteRows B ι, X u = 0 → X = 0)
    (j : ι) (b : H →L[ℂ] H) (hb : b ∈ B.commutant) (hsb : IsSelfAdjoint b)
    (he : ∀ k, b (u k) = if k = j then u j else 0) (t : ℝ) :
    modularPhase (orbitStandard (finiteRows B ι) u hc hs) t (oneSlot j (u j)) =
      oneSlot j (u j) := by
  have hm : (amplify b : E →L[ℂ] E) ∈ (finiteRows B ι).commutant := by
    apply mem_commutant_iff.mpr
    intro X hx
    have h := (StarSubalgebra.mem_centralizer_iff ℂ).mp
      (show X ∈ (finiteRows B ι).toStarSubalgebra from hx)
    exact (h _ ⟨b,hb,rfl⟩).1.symm
  have ha : star (amplify b : E →L[ℂ] E) = amplify b := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      amplify_inner,hsb.star_eq]
  have hd : star (rowBlock j j (1 : H →L[ℂ] H)) = rowBlock j j 1 := by
    rw [row_block_star,star_one]
  refine modular_kernel_fixed _ _ (common_orbit_offset_zero _ _ hc hs _
    (real_orbit_mem _ _ ⟨⟨_,row_block_mem B j j B.one_mem⟩,Subtype.ext hd⟩)
    ⟨⟨_,hm⟩,Subtype.ext ha⟩ ?_) t
  change amplify b u = oneSlot j (u j)
  ext k
  rw [amplify_apply,he,slot_apply]
end
end Entropy
