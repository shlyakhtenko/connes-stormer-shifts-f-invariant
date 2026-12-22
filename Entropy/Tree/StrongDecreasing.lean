import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.MonotoneConvergence

namespace Entropy
open Filter
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem strong_decreasing (P : ℕ → H →L[ℂ] H) (p : H →L[ℂ] H)
    (hs : ∀ n u v, ⟪P n u,v⟫_ℂ = ⟪u,P n v⟫_ℂ)
    (hd : ∀ m n : ℕ, m ≤ n → ∀ v, P m (P n v) = P n v)
    (hp : ∀ u v, ⟪p u,v⟫_ℂ = ⟪u,p v⟫_ℂ)
    (hi : ∀ v, p (p v) = p v)
    (hf : ∀ v, p v = v ↔ ∀ n, P n v = v) (v : H) :
    Tendsto (fun n => P n v) atTop (nhds (p v)) := by
  let a := fun n => ‖P n v‖ ^ 2
  have he (m n : ℕ) (h : m ≤ n) : dist (P n v) (P m v) ^ 2 = a m - a n := by
    have e : ⟪P n v,P m v⟫_ℂ = ⟪P n v,P n v⟫_ℂ := by
      rw [← hs,hd m n h,← hs n,hd n n le_rfl]
    rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),e,inner_self_eq_norm_sq]
    unfold a
    ring
  have hm : Antitone a := by
    intro m n h
    exact sub_nonneg.mp ((he m n h) ▸ sq_nonneg _)
  have hb : BddBelow (Set.range a) := ⟨0,by rintro _ ⟨n,rfl⟩; exact sq_nonneg _⟩
  have hc : CauchySeq (fun n => P n v) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨m,h⟩ := ((tendsto_atTop_ciInf hm hb).eventually
      (gt_mem_nhds (show (⨅ n, a n) < (⨅ n, a n) + ε ^ 2 from
        lt_add_of_pos_right _ (by positivity)))).exists
    refine ⟨m,fun n hn => ?_⟩
    have hl := ciInf_le hb n
    change dist (P n v) (P m v) < ε
    have he' := he m n hn
    change a m < _ at h
    nlinarith
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have hz' : p z = z := by
    apply (hf z).mpr
    intro m
    apply tendsto_nhds_unique (((P m).continuous.tendsto _).comp hz)
    apply hz.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (hd m n hn v).symm
  have e : z = p v := by
    apply ext_inner_right ℂ
    intro w
    rw [← hz',hp,hp]
    apply tendsto_nhds_unique (hz.inner tendsto_const_nhds)
    exact tendsto_const_nhds.congr fun n => by rw [hs,(hf _).mp (hi w) n]
  exact e ▸ hz

end
end Entropy
