import Entropy.Matrix.PolarApproximation

namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

theorem local_contraction_sequence {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (hm : u ∈ M) (B : ℕ → VonNeumannAlgebra H) (hb : ∀ n, B n ≤ stateCentralizer M ξ)
    (hmono : Monotone B)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ B n, ‖(u - a) ξ‖ < ε) :
    ∃ w : ℕ → H →L[ℂ] H, (∀ n, w n ∈ B n) ∧ (∀ n, ‖w n‖ ≤ 1) ∧
      Tendsto (fun n => ‖(u - w n) ξ‖) atTop (nhds 0) := by
  let S := fun n => {r : ℝ | ∃ a ∈ B n, ‖(u-a) ξ‖ = r}
  have hn (n) : (S n).Nonempty := ⟨_,0,(B n).zero_mem,rfl⟩
  have hl (n) : 0 ∈ lowerBounds (S n) := by
    rintro _ ⟨a,_,rfl⟩
    exact norm_nonneg _
  have hlim : Tendsto (fun n => sInf (S n)) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n,a,ha',he⟩ := ha ε hε
    filter_upwards [eventually_ge_atTop n] with m h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_csInf (hn m) (hl m))]
    exact lt_of_le_of_lt (csInf_le ⟨0,hl m⟩ (show ‖(u-a) ξ‖ ∈ S m from
      ⟨a,hmono h ha',rfl⟩)) he
  have hw (n : ℕ) : ∃ w ∈ B n, ‖w‖ ≤ 1 ∧
      ‖(u - w) ξ‖ ≤ 2 * (sInf (S n) + 1/((n:ℝ)+1)) := by
    obtain ⟨r,⟨a,he,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (hn n)
      (show sInf (S n) < sInf (S n) + 1/((n:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
    obtain ⟨w,hb',h₁,h₂⟩ := polar_local_bound M ξ hu hm (B n) (hb n) he
    exact ⟨w,hb',h₁,h₂.trans (by gcongr)⟩
  choose w hw' h₁ h₂ using hw
  exact ⟨w,hw',h₁,squeeze_zero (fun _ => norm_nonneg _) h₂
    (by simpa using (hlim.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2:ℝ))⟩

end
end Entropy
