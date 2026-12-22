import Entropy.Matrix.RelativeCost
import Entropy.Matrix.DirectedIntegral

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (u v : H) (B : VonNeumannAlgebra H) {t : ℝ}

theorem vector_cost (x : H →L[ℂ] H) :
    relativeCost u (vecForm v) t x = ‖u - x u‖^2 + t * ‖star x v‖^2 := by
  have he : (vecForm v (x * star x)).re = ‖star x v‖^2 := by
    change (⟪v,x (star x v)⟫_ℂ).re = _
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [relativeCost,he]

theorem vector_inf_le (ht : 0 ≤ t) (x : H →L[ℂ] H) (hx : x ∈ B) :
    relativeInf u B (vecForm v) t ≤ ‖u - x u‖^2 + t * ‖star x v‖^2 := by
  rw [← vector_cost]
  refine csInf_le ⟨0,?_⟩ ⟨x,hx,rfl⟩
  rintro _ ⟨y,_,rfl⟩
  rw [vector_cost]
  positivity

theorem le_vector_inf {c : ℝ}
    (h : ∀ x ∈ B, c ≤ ‖u - x u‖^2 + t * ‖star x v‖^2) :
    c ≤ relativeInf u B (vecForm v) t := by
  unfold relativeInf
  refine le_csInf ⟨_,0,B.zero_mem,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [vector_cost]
  exact h x hx

theorem vector_inf_trial (hu : ‖u‖ = 1) (ht : 0 ≤ t) (y : H →L[ℂ] H)
    (hy : y ∈ B) (he : y u = u) {d : ℝ} (hd : 0 < d) (hn : ‖star y v‖^2 = d⁻¹) :
    relativeInf u B (vecForm v) t ≤ t/(t+d) := by
  let a : ℂ := ↑(d/(t+d))
  apply (vector_inf_le u v B ht (a • y) (B.toStarSubalgebra.smul_mem hy a)).trans
  rw [star_smul,ContinuousLinearMap.smul_apply,he,ContinuousLinearMap.smul_apply,
    show u - a • u = (1-a) • u by rw [sub_smul,one_smul],norm_smul,hu,mul_one,
    norm_smul,norm_star,mul_pow,hn]
  simp only [a,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sq_abs]
  have htd : 0 < t+d := by positivity
  field_simp
  exact le_of_eq (by ring)

theorem vector_inf_directed (ht : 0 ≤ t) (D : Set (VonNeumannAlgebra H)) (hn : D.Nonempty)
    (hd : DirectedOn (· ≤ ·) D) :
    IsGLB ((fun A => relativeInf u A (vecForm v) t) '' D)
      (relativeInf u (sSup D) (vecForm v) t) := by
  constructor
  · rintro _ ⟨A,ha,rfl⟩
    exact le_vector_inf u v A fun x hx => vector_inf_le u v _ ht x (le_sSup ha hx)
  intro c hc
  let U := directedUnion D hn hd
  have he : ∀ x ∈ U.topologicalClosure, c ≤ ‖u - x u‖^2 + t * ‖star x v‖^2 := by
    intro a ha
    rw [← SetLike.mem_coe,StarSubalgebra.topologicalClosure_coe] at ha
    refine closure_minimal (t := {x : H →L[ℂ] H | c ≤ ‖u - x u‖^2 + t * ‖star x v‖^2})
      ?_ (isClosed_le continuous_const (by fun_prop)) ha
    rintro x ⟨A,ha,hx⟩
    exact (hc ⟨A,ha,rfl⟩).trans (vector_inf_le u v A ht x hx)
  apply le_vector_inf
  intro x hx
  have hm := mixed_closure (normClosedRep U) u (fun _ : Unit => v) x (directed_sup_le D hn hd hx)
  have h : ∀ i, Continuous (fun y : PiLp 2 (fun _ : Option Unit => H) => y i) := PiLp.continuous_apply 2 _
  refine closure_minimal (t := {y : PiLp 2 (fun _ : Option Unit => H) | c ≤ ‖u - y none‖^2 + t * ‖y (some ())‖^2})
    ?_ (isClosed_le continuous_const (by fun_prop)) hm
  rintro _ ⟨a,rfl⟩
  exact he a.val a.property

end
end Entropy
