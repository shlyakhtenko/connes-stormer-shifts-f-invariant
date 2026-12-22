import Entropy.Matrix.AmplifiedFactor
import Entropy.Matrix.Compression
namespace Entropy
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
variable {M : AlgebraData} {I K : Type} [DecidableEq I] [Fintype I]

structure DomainBlock (b : I → I → M) (r : I → K) : Prop where
  adj : ∀ i j, star (b i j) = b j i
  van : ∀ i j, r i ≠ r j → b i j = 0
  mul : ∀ i j k l, r i = r j → r k = r l →
    b i j * b k l = if j = k then b i l else 0

variable (b : I → I → M) (r : I → K) (h : DomainBlock b r)
  (τ : M →ₗ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x))

include h ht in
theorem domain_block_trace (i j : I) : τ (b i j) = if i = j then τ (b i i) else 0 := by
  by_cases he : i = j
  · subst j; simp
  rw [if_neg he]
  by_cases hr : r i = r j
  · have a := ht (b i i) (b i j)
    rwa [h.mul _ _ _ _ rfl hr,h.mul _ _ _ _ hr rfl,if_pos rfl,if_neg (Ne.symm he),map_zero] at a
  rw [h.van _ _ hr,map_zero]

include h ht in
theorem domain_block_entry (u : Channel (fullMatrix I) M)
    (hu : ∀ i j, u (single i j 1) = b i j) (i j : I) (hr : r i = r j)
    (X : Matrix I I ℂ) : τ (b i j * u X) = X j i * τ (b i i) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B ha hb => rw [map_add,mul_add,map_add,ha,hb,Matrix.add_apply,add_mul]
  | h_std_basis k l z =>
    have hz : single k l z = z • single k l (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,hu,mul_smul_comm,map_smul,smul_eq_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases he : j = k
    · subst k
      by_cases hf : i = l
      · subst l
        rw [h.mul _ _ _ _ hr hr.symm,if_pos rfl]
        simp
      simp only [single_apply,eq_comm (a := i) (b := l),hf,Ne.symm hf,and_false,
        if_false,mul_zero,zero_mul]
      by_cases hl : r j = r l
      · rw [h.mul _ _ _ _ hr hl,if_pos rfl,domain_block_trace b r h τ ht,if_neg hf,mul_zero]
      rw [h.van j l hl,mul_zero,map_zero,mul_zero]
    have hh : single k l (1 : ℂ) j i = 0 := by simp [single_apply,he,(Ne.symm he)]
    rw [hh,mul_zero,zero_mul]
    by_cases hl : r k = r l
    · rw [h.mul _ _ _ _ hr hl,if_neg he,map_zero,mul_zero]
    rw [h.van k l hl,mul_zero,map_zero,mul_zero]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hv : ∀ a, ⟪ξ,π a ξ⟫_ℂ = τ a)

include h ht hv in
theorem domain_block_pair (i j k l : I) (hi : r i = r k) (hj : r j = r l) (a : M) :
    ⟪π (b i k) ξ,π a (π (b j l) ξ)⟫_ℂ = if l = k then τ (b j i * a) else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,h.adj,← ContinuousLinearMap.mul_apply,← map_mul,
    ← ContinuousLinearMap.mul_apply,← map_mul,hv,ht,← mul_assoc (b j l),
    h.mul _ _ _ _ hj hi.symm]
  split <;> simp
include h ht hv in
theorem domain_block_zero (i j : I) (hr : r i = r j) (hz : τ (b i i) = 0) (a : M) :
    τ (b i j * a) = 0 := by
  have hh := domain_block_pair b r h τ ht π ξ hv i i i i rfl rfl 1
  rw [map_one,ContinuousLinearMap.one_apply,if_pos rfl,mul_one,hz,inner_self_eq_zero] at hh
  rw [← hv,map_mul,ContinuousLinearMap.mul_apply,← (h.mul i i i j rfl hr).trans (if_pos rfl),
    map_mul,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,← map_star,h.adj,hh,inner_zero_left]

include h ht hv in
theorem domain_normalizer [Nonempty I] :
    ∃ c : K → ℂ, ∀ i, τ (b i i) ≠ 0 → conj (c (r i)) * c (r i) * τ (b i i) = 1 := by
  let o := Function.invFun r
  refine ⟨fun k => (‖π (b (o k) (o k)) ξ‖ : ℂ)⁻¹,?_⟩
  intro i hi
  let j := o (r i)
  have hj : r j = r i := Function.invFun_eq ⟨i,rfl⟩
  have he : τ (b i i) = (‖π (b j j) ξ‖ : ℂ)^2 := by
    have a := ht (b i j) (b j i)
    rw [h.mul _ _ _ _ hj.symm hj,h.mul _ _ _ _ hj hj.symm,if_pos rfl,if_pos rfl] at a
    have hh := domain_block_pair b r h τ ht π ξ hv j j j j rfl rfl 1
    rw [map_one,ContinuousLinearMap.one_apply,if_pos rfl,mul_one,inner_self_eq_norm_sq_to_K] at hh
    exact a.trans hh.symm
  have hn : (‖π (b j j) ξ‖ : ℂ) ≠ 0 := fun hz => hi (by rw [he,hz]; norm_num)
  change conj (‖π (b j j) ξ‖ : ℂ)⁻¹ * (‖π (b j j) ξ‖ : ℂ)⁻¹ * τ (b i i) = 1
  rw [he,map_inv₀,Complex.conj_ofReal]
  field_simp
include h ht hv in
theorem domain_block_expectation [Nonempty I] (hn : ⟪ξ,ξ⟫_ℂ = 1)
    (u : Channel (fullMatrix I) M) (hu : ∀ i j, u (single i j 1) = b i j) :
    ∃ E : Channel M (fullMatrix I), ∀ a i j, τ (b i j * u (E a)) = τ (b i j * a) := by
  classical
  obtain ⟨c,hc⟩ := domain_normalizer b r h τ ht π ξ hv
  let o := fun i => Function.invFun r (r i)
  have ho (i) : r i = r (o i) := (Function.invFun_eq ⟨i,rfl⟩).symm
  let z := fun i => c (r i) • π (b i (o i)) ξ
  have hz (i j) (a : M) : ⟪z i,π a (z j)⟫_ℂ =
      conj (c (r i)) * (c (r j) * (if o j = o i then τ (b j i * a) else 0)) := by
    unfold z
    rw [map_smul,inner_smul_left,inner_smul_right,domain_block_pair b r h τ ht π ξ hv i j _ _ (ho i) (ho j)]
  let v := fun i => if τ (b i i) = 0 then oneSlot (some i) ξ else oneSlot (none : Option I) (z i)
  have hvv (i j) : ⟪v i,v j⟫_ℂ = if i = j then 1 else 0 := by
    by_cases he : i = j
    · subst j
      by_cases hi : τ (b i i) = 0
      · simp only [v,if_pos hi,if_true,finite_slot_pair_left,slot_apply,hn]
      have hh := hz i i 1
      rw [map_one,ContinuousLinearMap.one_apply,if_pos rfl,mul_one,← mul_assoc,hc i hi] at hh
      simp only [v,if_neg hi,if_true,finite_slot_pair_left,slot_apply,hh]
    have hh := hz i j 1
    rw [map_one,ContinuousLinearMap.one_apply,mul_one,domain_block_trace b r h τ ht,if_neg (Ne.symm he)] at hh
    by_cases hi : τ (b i i) = 0 <;> by_cases hj : τ (b j j) = 0 <;>
      simp [v,hi,hj,finite_slot_pair_left,slot_apply,he,hh]
  let ρ := (amplifyHom (Option I)).comp π
  let E := compressChannel ρ v hvv
  refine ⟨E,?_⟩
  intro a i j
  by_cases hr : r i = r j
  · rw [domain_block_entry b r h τ ht u hu i j hr]
    by_cases hi : τ (b i i) = 0
    · rw [hi,mul_zero,domain_block_zero b r h τ ht π ξ hv i j hr hi]
    have hj : τ (b j j) ≠ 0 := by
      have eq := ht (b i j) (b j i)
      rw [h.mul _ _ _ _ hr hr.symm,h.mul _ _ _ _ hr.symm hr,if_pos rfl,if_pos rfl] at eq
      exact eq ▸ hi
    have he : o i = o j := congrArg (Function.invFun r) hr
    change ⟪v j,amplify (π a) (v i)⟫_ℂ * τ (b i i) = _
    simp only [v,if_neg hi,if_neg hj,finite_slot_pair_left,amplify_apply,slot_apply,if_true,hz,
      if_pos he,← hr]
    calc
      _ = (conj (c (r i)) * c (r i) * τ (b i i)) * τ (b i j * a) := by ring
      _ = _ := by rw [hc i hi,one_mul]
  rw [h.van _ _ hr,zero_mul,zero_mul]
end
end Entropy
