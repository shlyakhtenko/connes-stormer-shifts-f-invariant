import Entropy.Matrix.EigenGraph
import Entropy.Matrix.GraphTest

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

local notation "K" => PiLp 2 (fun _ : Bool => H)

def eigenPairs : Set K :=
  {p | ∃ (a : H →L[ℂ] H) (c : ℝ), 0 < c ∧ stateEigen M ξ (c^2) a ∧
    p = graphPair (a ξ) ((c : ℂ) • a ξ)}

theorem eigen_ext (hd : Dense (Submodule.span ℂ (eigenVectors M ξ) : Set H))
    {u v : H} (h : ∀ (a : H →L[ℂ] H) (c : ℝ), 0 < c → stateEigen M ξ (c^2) a →
      ⟪a ξ,u⟫_ℂ = ⟪a ξ,v⟫_ℂ) : u = v := by
  apply ext_inner_left ℂ
  intro x
  refine closure_minimal (s := (Submodule.span ℂ (eigenVectors M ξ) : Set H))
    (t := {z | ⟪z,u⟫_ℂ = ⟪z,v⟫_ℂ}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) (hd x)
  intro y hy
  change ⟪y,u⟫_ℂ = ⟪y,v⟫_ℂ
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left,inner_add_left,hx,hy]
  | smul _ _ _ hx => rw [inner_smul_left,inner_smul_left,hx]
  | mem _ hx => obtain ⟨a,c,hc,ha,rfl⟩ := hx; exact h a c hc ha

theorem eigen_approx (hd : Dense (Submodule.span ℂ (eigenVectors M ξ) : Set H))
    (p : K) (h : ∀ (a : H →L[ℂ] H) (c : ℝ), 0 < c → stateEigen M ξ (c^2) a →
      ⟪a ξ,p true⟫_ℂ = (c : ℂ) * ⟪a ξ,p false⟫_ℂ) :
    p ∈ (Submodule.span ℂ (eigenPairs M ξ)).topologicalClosure := by
  let D := (Submodule.span ℂ (eigenPairs M ξ)).topologicalClosure
  letI : CompleteSpace D := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let q := D.starProjection p
  let r := p - q
  have hr : r ∈ Dᗮ := D.sub_starProjection_mem_orthogonal p
  have hz (a : H →L[ℂ] H) (c : ℝ) (hc : 0 < c) (ha : stateEigen M ξ (c^2) a) :
      ⟪a ξ,r false⟫_ℂ = 0 ∧ ⟪a ξ,r true⟫_ℂ = 0 := by
    have ht : ⟪a ξ,q true⟫_ℂ = (c : ℂ) * ⟪a ξ,q false⟫_ℂ := by
      refine closure_minimal (s := (Submodule.span ℂ (eigenPairs M ξ) : Set K))
        (t := {z | ⟪a ξ,z true⟫_ℂ = (c : ℂ) * ⟪a ξ,z false⟫_ℂ}) ?_
        (isClosed_eq (by fun_prop) (by fun_prop)) (D.starProjection_apply_mem p)
      intro z hz
      change ⟪a ξ,z true⟫_ℂ = (c : ℂ) * ⟪a ξ,z false⟫_ℂ
      induction hz using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ hx hy => simp only [PiLp.add_apply,inner_add_right,hx,hy,mul_add]
      | smul _ _ _ hx => simp only [PiLp.smul_apply,inner_smul_right,hx]; ring
      | mem _ hx =>
        obtain ⟨b,d,hd,hb,rfl⟩ := hx
        simp only [graphPair,PiLp.add_apply,slot_apply]
        by_cases e : d^2 = c^2
        · have : d = c := by nlinarith
          simp [this]
        simp [eigen_orthogonal ξ M ha hb e]
    have ht' : ⟪a ξ,r true⟫_ℂ = (c : ℂ) * ⟪a ξ,r false⟫_ℂ := by
      simp only [r,PiLp.sub_apply,inner_sub_right,ht,h a c hc ha,mul_sub]
    have ho := (Submodule.mem_orthogonal D r).mp hr (graphPair (a ξ) ((c : ℂ) • a ξ))
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,c,hc,ha,rfl⟩))
    rw [graphPair,inner_add_left,slot_pair_left,slot_pair_left,inner_smul_left,
      Complex.conj_ofReal,ht',← mul_assoc,← one_add_mul] at ho
    have hn : (1:ℂ) + c*c ≠ 0 := by exact_mod_cast (show (1:ℝ) + c*c ≠ 0 by positivity)
    have h0 := (mul_eq_zero.mp ho).resolve_left hn
    exact ⟨h0,by rw [ht',h0,mul_zero]⟩
  have he : r = 0 := by
    ext i
    apply eigen_ext M ξ hd
    intro a c hc ha
    cases i <;> simp [hz a c hc ha]
  exact (sub_eq_zero.mp he).symm ▸ (D.starProjection_apply_mem p : q ∈ D)

end
end Entropy
