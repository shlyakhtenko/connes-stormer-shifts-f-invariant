import Entropy.Matrix.ModularEigen

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped ComplexConjugate
variable (N : VonNeumannAlgebra H) (v : H) {t : ℝ} {x : H →L[ℂ] H}

theorem central_norm (hx : x ∈ stateCentralizer N v) : ‖star x v‖ = ‖x v‖ := by
  obtain ⟨hm,he⟩ := (stateCentralizer_iff N v x).mp hx
  have ht := he (star x) (N.toStarSubalgebra.star_mem' hm)
  simp only [ContinuousLinearMap.star_eq_adjoint] at ht
  conv_lhs at ht => rw [← ContinuousLinearMap.adjoint_inner_left x]
  conv_rhs at ht => rw [ContinuousLinearMap.adjoint_inner_right x]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    ContinuousLinearMap.star_eq_adjoint,ht]

def oppositeCyclic := DenseRange (fun a : N.commutant.toStarSubalgebra => a.val v)

theorem pair_dense_mem (C : VonNeumannAlgebra H) {J : Type}
    (D : J → H →L[ℂ] H) (hd : DenseRange (fun a => D a v))
    (hc : ∀ a, D a ∈ C.commutant)
    (hx : ∀ a, x * D a = D a * x) (hs : ∀ a, star x * D a = D a * star x)
    (he : (x v,star x v) ∈ closure ((fun a : H →L[ℂ] H => (a v,star a v)) '' (C : Set (H →L[ℂ] H)))) :
    x ∈ C := by
  rw [← commutant_commutant C,mem_commutant_iff]
  intro y hy
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro w
  refine hd.induction_on₂ (p := fun a b => ⟪(y*x) a,b⟫_ℂ = ⟪(x*y) a,b⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ u w
  intro a b
  have h (z : H →L[ℂ] H) (hm : z * D a = D a * z) (hn : star z * D b = D b * star z) :
      ⟪(y*z) ((D a) v),(D b) v⟫_ℂ = ⟪(z*y) ((D a) v),(D b) v⟫_ℂ ↔
      ⟪y ((D a) (z v)),(D b) v⟫_ℂ = ⟪y ((D a) v),(D b) (star z v)⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply z,hm,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_right z,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply (star z),hn,ContinuousLinearMap.mul_apply]
  apply (h x (hx a) (hs b)).mpr
  refine closure_minimal (t := {p : H × H |
    ⟪y ((D a) p.1),(D b) v⟫_ℂ = ⟪y ((D a) v),(D b) p.2⟫_ℂ}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) he
  rintro _ ⟨z,hz,rfl⟩
  apply (h z (mem_commutant_iff.mp (hc a) _ hz)
    (mem_commutant_iff.mp (hc b) _ (C.toStarSubalgebra.star_mem' hz))).mp
  rw [mem_commutant_iff.mp hy z hz]

theorem pair_closure (hd : oppositeCyclic N v) (C : VonNeumannAlgebra H)
    (hc : C ≤ N) (hx : x ∈ N)
    (he : (x v,star x v) ∈ closure ((fun a : H →L[ℂ] H => (a v,star a v)) '' (C : Set (H →L[ℂ] H)))) :
    x ∈ C := by
  exact pair_dense_mem v C (fun a : N.commutant.toStarSubalgebra => a.val) hd
    (fun a => vn_commute_mono hc a.property)
    (fun a => mem_commutant_iff.mp a.property _ hx)
    (fun a => mem_commutant_iff.mp a.property _ (N.toStarSubalgebra.star_mem' hx)) he

theorem central_approx_mem (hd : oppositeCyclic N v) (C : VonNeumannAlgebra H)
    (hc : C ≤ stateCentralizer N v) (hx : x ∈ stateCentralizer N v)
    (he : ∀ ε : ℝ, 0 < ε → ∃ y ∈ C, ‖(x-y) v‖^2 < ε) : x ∈ C := by
  have hn : stateCentralizer N v ≤ N := fun a ha => ((stateCentralizer_iff N v a).mp ha).1
  apply pair_closure N v hd C (le_trans hc hn) (hn hx)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y,hy,h⟩ := he (ε^2) (by positivity)
  have hlt : ‖(x-y) v‖ < ε := by nlinarith [norm_nonneg ((x-y) v)]
  have hh := central_norm N v ((stateCentralizer N v).toStarSubalgebra.sub_mem hx (hc hy))
  refine ⟨_,⟨y,hy,rfl⟩,?_⟩
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
  simp only [ContinuousLinearMap.sub_apply,star_sub] at hlt hh
  exact ⟨hlt,hh.trans_lt hlt⟩

end
end Entropy
