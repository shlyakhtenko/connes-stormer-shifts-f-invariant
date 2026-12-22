import Entropy.Matrix.MirrorCorner
import Entropy.Matrix.SiteEntries

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

theorem matched_unit {I : Type} [Fintype I] [DecidableEq I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (i j : I)
    {s : ℝ} (he : stateEigen M ξ s (siteUnit f i j))
    (hn : vecForm ξ (siteUnit f j j) ≠ 0)
    (ht : vecForm ξ (siteUnit f i i) = (t:ℂ) * vecForm ξ (siteUnit f j j)) :
    let w := siteUnit f i j
    stateEigen M ξ t w ∧ star w*w = siteUnit f j j ∧ w*star w = siteUnit f i i ∧
      ∀ b, Commute b (star w) → w*(siteUnit f j j*b)*star w = siteUnit f i i*b := by
  intro w
  have hl : star w*w = siteUnit f j j := by simp [w,site_unit_star,site_unit_mul]
  have hr : w*star w = siteUnit f i i := by simp [w,site_unit_star,site_unit_mul]
  have h := he.2 (star w) (M.toStarSubalgebra.star_mem' he.1)
  change vecForm ξ (w*star w) = (s:ℂ) * vecForm ξ (star w*w) at h
  rw [hr,hl,ht] at h
  have hst : t = s := Complex.ofReal_injective (mul_right_cancel₀ hn h)
  refine ⟨hst.symm ▸ he,hl,hr,fun b hb => ?_⟩
  have hw : w*siteUnit f j j = w := by simp [w,site_unit_mul]
  rw [← mul_assoc,hw,mul_assoc,hb.eq,← mul_assoc,hr]

end
end Entropy
