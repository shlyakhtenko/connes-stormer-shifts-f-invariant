import Entropy.Matrix.SelfAdjointDensity

namespace Entropy
open WithLp Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : AlgebraData} (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem sa_strong_net (T : H →L[ℂ] H) (ht : T ∈ normalClosure π) (hs : IsSelfAdjoint T) :
    ∃ u : Finset H × ℕ → selfAdjoint M.carrier,
      ∀ x : H, Tendsto (fun j => π (u j).val x) atTop (𝓝 (T x)) := by
  classical
  let v := fun A : Finset H => toLp 2 (fun i : A => (i : H))
  have h (j : Finset H × ℕ) : ∃ a : selfAdjoint M.carrier,
      ∀ x ∈ j.1, dist (π a.val x) (T x) < 1 / ((j.2 : ℝ) + 1) := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp
      (sa_finite_density π (v j.1) T ht hs) (1 / ((j.2 : ℝ) + 1)) (by positivity)
    refine ⟨a,fun x hx => ?_⟩
    rw [dist_comm,dist_eq_norm]
    rw [dist_eq_norm] at ha
    exact lt_of_le_of_lt (PiLp.norm_apply_le
      (amplify T (v j.1) - saOrbit π (v j.1) a) (⟨x,hx⟩ : j.1)) ha
  choose u hu using h
  refine ⟨u,fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (({x} : Finset H),n)] with j hj
  refine (hu j x (hj.1 (Finset.mem_singleton_self x))).trans_le ?_
  exact (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (show n ≤ j.2 from hj.2)) 1)).trans hn.le

end
end Entropy
