import Entropy.Matrix.DomainBlock
import Entropy.Matrix.FaithfulVector
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {T : AlgebraData} (ω : T →ₚ[ℂ] ℂ)

theorem domain_gns_trace (ht : ∀ a b, ω (a*b) = ω (b*a)) :
    let π := ω.gnsStarAlgHom
    let ξ := cyclicVector ω
    let B := normalClosure π
    (∀ a ∈ B, ∀ b ∈ B, ⟪ξ,a (b ξ)⟫_ℂ = ⟪ξ,b (a ξ)⟫_ℂ) ∧
      ∀ a ∈ B, a ξ = 0 → a = 0 := by
  intro π ξ B
  have h (x : T) : π x ∈ stateCentralizer B ξ := by
    apply (centralizer_local_test ξ π _ (normalClosure_contains π x)).mpr
    intro y
    have he (z) : ⟪ξ,π z ξ⟫_ℂ = ω z := by
      simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair ω 1 z
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,← map_mul,
      ← map_mul,he,he,ht]
  have tr (a) (ha : a ∈ B) (b) (hb : b ∈ B) : ⟪ξ,a (b ξ)⟫_ℂ = ⟪ξ,b (a ξ)⟫_ℂ := by
    have hh := (centralizer_local_test ξ π a ha).mpr (fun x =>
      ((stateCentralizer_iff B ξ _).mp (h x)).2 a ha |>.symm)
    exact ((stateCentralizer_iff B ξ _).mp hh).2 b hb
  refine ⟨tr,?_⟩
  intro a ha hz
  have has := B.toStarSubalgebra.star_mem' ha
  have hs : star a ξ = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      star_star,tr a ha _ has,hz,map_zero,inner_zero_right]
  apply ContinuousLinearMap.ext
  intro x
  refine closure_minimal (s := Set.range (fun y => π y ξ))
    (t := {z | a z = 0}) ?_ (isClosed_eq a.continuous continuous_const) (cyclic_dense ω x)
  rintro _ ⟨y,rfl⟩
  change a (π y ξ) = 0
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  let b := π y
  have hb := normalClosure_contains π y
  change ⟪a (b ξ),a (b ξ)⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  have he := tr (star b * star a * a) (B.mul_mem (B.mul_mem (B.toStarSubalgebra.star_mem' hb) has) ha) b hb
  simp only [ContinuousLinearMap.mul_apply,hz,map_zero,inner_zero_right] at he
  exact he

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : Set (H →L[ℂ] H))

theorem domain_generated_stable (U : H ≃ₗᵢ[ℂ] H) (h : ∀ x ∈ S, U.conjStarAlgEquiv x ∈ S)
    (a : H →L[ℂ] H) (ha : a ∈ generatedVN S) : U.conjStarAlgEquiv a ∈ generatedVN S := by
  rw [generatedVN,mem_commutant_iff] at ha ⊢
  intro b hb
  have hh : U.conjStarAlgEquiv.symm b ∈ operatorsCommutant S := by
    change b ∈ StarSubalgebra.centralizer ℂ S at hb
    change _ ∈ StarSubalgebra.centralizer ℂ S
    rw [StarSubalgebra.mem_centralizer_iff] at hb ⊢
    intro x hx
    have hi : Function.Injective U.conjStarAlgEquiv := U.conjStarAlgEquiv.injective
    constructor
    · apply hi
      rw [map_mul,map_mul,StarAlgEquiv.apply_symm_apply]
      exact (hb _ (h x hx)).1
    apply hi
    rw [map_mul,map_mul,StarAlgEquiv.apply_symm_apply,map_star]
    exact (hb _ (h x hx)).2
  simpa only [map_mul,StarAlgEquiv.apply_symm_apply] using congrArg U.conjStarAlgEquiv (ha _ hh)
theorem domain_generated_orbit (ho : 1 ∈ S) (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (hs : ∀ x ∈ S, star x ∈ S) (ξ : H) (a : H →L[ℂ] H) (ha : a ∈ generatedVN S)
    (hz : ∀ x ∈ S, ⟪ξ,x (a ξ)⟫_ℂ = 0) : a ξ = 0 := by
  let V := Submodule.span ℂ ((fun x : H →L[ℂ] H => x ξ) '' S)
  let W := V.topologicalClosure
  have hi (x) (hx : x ∈ S) : Set.MapsTo x (W : Set H) (W : Set H) := by
    have h : Set.MapsTo x (V : Set H) (V : Set H) := by
      intro v hv
      change v ∈ Submodule.span ℂ _ at hv
      change x v ∈ V
      induction hv using Submodule.span_induction with
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact V.add_mem hy hz
      | smul c y _ hy => rw [map_smul]; exact V.smul_mem c hy
      | mem y hy =>
        obtain ⟨z,hz,rfl⟩ := hy
        exact Submodule.subset_span ⟨x*z,hm _ hx _ hz,rfl⟩
    exact h.closure x.continuous
  have hp (x) (hx : x ∈ S) : x * W.starProjection = W.starProjection * x := by
    apply ContinuousLinearMap.ext
    intro w
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hi x hx (Submodule.starProjection_apply_mem _ w)
    intro z h
    change ⟪x w - x (W.starProjection w),z⟫_ℂ = 0
    rw [← map_sub x,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.starProjection_inner_eq_zero _ _ (hi _ (hs _ hx) h)
  have hc : W.starProjection ∈ operatorsCommutant S := by
    change _ ∈ StarSubalgebra.centralizer ℂ S
    rw [StarSubalgebra.mem_centralizer_iff]
    exact fun x hx => ⟨hp x hx,hp _ (hs _ hx)⟩
  have hξ : ξ ∈ W := Submodule.le_topologicalClosure V (Submodule.subset_span ⟨1,ho,rfl⟩)
  have hax : a ξ ∈ W := by
    have he := DFunLike.congr_fun (mem_commutant_iff.mp ha _ hc) ξ
    change W.starProjection (a ξ) = a (W.starProjection ξ) at he
    rw [Submodule.starProjection_eq_self_iff.mpr hξ] at he
    exact Submodule.starProjection_eq_self_iff.mp he
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine closure_minimal (s := (V : Set H)) (t := {z | ⟪z,a ξ⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) hax
  intro z h
  change z ∈ Submodule.span ℂ _ at h
  change ⟪z,a ξ⟫_ℂ = 0
  induction h using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_left,hy,hz,zero_add]
  | smul c y _ hy => rw [inner_smul_left,hy,mul_zero]
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    exact (ContinuousLinearMap.adjoint_inner_right x ξ (a ξ)).symm.trans (hz _ (hs _ hx))
end
end Entropy
