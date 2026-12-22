import Entropy.Matrix.ModuleVariationalEigen
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ξ : H)

theorem module_eigen_generation (h : eigenSpanState B ξ) (y : H →L[ℂ] H)
    (hy : ∀ c : ℝ, 0 < c → ∀ a, stateEigen B ξ (c^2) a → y*a = a*y) :
    y ∈ B.commutant := by
  obtain ⟨J,_,hi,hj,he⟩ := eigen_conjugation B ξ h.2
  have hJ := anti_continuous J hj
  have hd := eigen_cyclic B.commutant ξ (module_eigen_dual B ξ h).1.2
  refine mem_commutant_iff.mpr ?_
  intro b hb
  ext v
  apply ext_inner_left ℂ
  intro w
  refine hd.induction_on (p := fun u => ⟪u,b (y v)⟫_ℂ = ⟪u,y (b v)⟫_ℂ) w
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro d
  refine hd.induction_on (p := fun u => ⟪d.val ξ,b (y u)⟫_ℂ = ⟪d.val ξ,y (b u)⟫_ℂ) v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro e
  let P := fun z : PiLp 2 (fun _ : Bool => H) =>
    ⟪d.val (J (z true)),y (e.val ξ)⟫_ℂ = ⟪d.val ξ,y (e.val (z false))⟫_ℂ
  have eq (a : H →L[ℂ] H) (ha : a ∈ B) :
      P (graphPair (a ξ) (J (star a ξ))) ↔
      ⟪d.val ξ,a (y (e.val ξ))⟫_ℂ = ⟪d.val ξ,y (a (e.val ξ))⟫_ℂ := by
    have hd' := DFunLike.congr_fun (mem_commutant_iff.mp d.property _ (B.toStarSubalgebra.star_mem' ha)) ξ
    have he' := DFunLike.congr_fun (mem_commutant_iff.mp e.property _ ha) ξ
    simp only [ContinuousLinearMap.mul_apply] at hd' he'
    rw [ContinuousLinearMap.star_eq_adjoint] at hd'
    simp [P,graphPair,slot_apply,hi,← hd',← he',ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  apply (eq b hb).mp
  refine closure_minimal (s := (Submodule.span ℂ (eigenPairs B ξ) : Set (PiLp 2 (fun _ : Bool => H))))
    (t := {z | P z}) ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    (eigen_pair_mem B ξ J hi hj he h.2 hb)
  intro z hz
  change ⟪d.val (J (z true)),y (e.val ξ)⟫_ℂ = ⟪d.val ξ,y (e.val (z false))⟫_ℂ
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hv =>
    simp only [PiLp.add_apply,map_add,inner_add_right,inner_add_left,hu,hv]
  | smul _ _ _ hu =>
    simp only [PiLp.smul_apply,map_smulₛₗ,RingHom.id_apply,inner_smul_right,
      inner_smul_left,starRingEnd_self_apply,hu]
  | mem _ hz =>
    obtain ⟨a,c,hc,ha,rfl⟩ := hz
    have hk : J (star a ξ) = (c : ℂ) • a ξ := by
      rw [he _ _ (inv_pos.mpr hc) (reciprocal_eigen B ξ hc ha),star_star,
        Complex.ofReal_inv,inv_inv]
    rw [← hk]
    apply (eq a ha.1).mpr
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply y,hy c hc a ha]
end
end Entropy
