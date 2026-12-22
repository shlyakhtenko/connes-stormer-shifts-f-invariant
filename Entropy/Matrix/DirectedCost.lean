import Entropy.Matrix.MixedClosure
import Entropy.Matrix.DirectedUnion

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

open WithLp
local notation "J" => Option (I × I)
local notation "K" => PiLp 2 (fun _ : J => H)
variable (v : H) (t : ℝ)

def tupleCost (y : K) : ℝ :=
  ‖v - y none‖ ^ 2 + t * ((∑ i : I, ∑ k : I, ‖y (some (i,k))‖ ^ 2) / Fintype.card I)

omit [InnerProductSpace ℂ H] [CompleteSpace H] [DecidableEq I] in
theorem tuple_cost_continuous : Continuous (tupleCost (I := I) v t) := by
  unfold tupleCost
  have h : ∀ i, Continuous (fun y : K => y i) := PiLp.continuous_apply 2 _
  fun_prop

theorem site_cost_continuous : Continuous (siteCost f v t) := by
  unfold siteCost traceEnergy
  fun_prop

theorem cost_transfer (U : StarSubalgebra ℂ (H →L[ℂ] H)) (c : ℝ)
    (hc : ∀ x ∈ U, c ≤ siteCost f v t x)
    (x : H →L[ℂ] H) (hx : x ∈ normalClosure (normClosedRep U)) :
    c ≤ siteCost f v t x := by
  let w := fun p : I × I => siteUnit f p.1 p.2 v
  have he : ∀ a ∈ U.topologicalClosure, c ≤ siteCost f v t a := by
    intro a ha
    rw [← SetLike.mem_coe,StarSubalgebra.topologicalClosure_coe] at ha
    exact closure_minimal (t := {b | c ≤ siteCost f v t b}) (fun b hb => hc b hb)
      (isClosed_le continuous_const (site_cost_continuous f v t)) ha
  have hm := mixed_closure (normClosedRep U) v w x hx
  refine closure_minimal (t := {y : K | c ≤ tupleCost v t y}) ?_
    (isClosed_le continuous_const (tuple_cost_continuous v t)) hm
  rintro _ ⟨a,rfl⟩
  exact he a.val a.property

theorem directed_inf (ht : 0 ≤ t) (D : Set (VonNeumannAlgebra H)) (hn : D.Nonempty)
    (hd : DirectedOn (· ≤ ·) D) :
    IsGLB ((fun B => siteInf f v B t) '' D) (siteInf f v (sSup D) t) := by
  constructor
  · rintro _ ⟨B,hb,rfl⟩
    exact site_inf_anti f v B ht (le_sSup hb)
  · intro c hc
    refine le_site_inf f v _ fun x hx =>
      cost_transfer f v t (directedUnion D hn hd) c ?_ x (directed_sup_le D hn hd hx)
    rintro y ⟨B,hb,hy⟩
    exact (hc ⟨B,hb,rfl⟩).trans (site_inf_le f v B ht y hy)

end
end Entropy
