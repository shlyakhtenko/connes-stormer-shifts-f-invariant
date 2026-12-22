import Entropy.Matrix.Partition

namespace Entropy
open Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem classical_conditional_nonneg (ρ : Density (I × J))
    (hc : ∀ i k : I, i ≠ k → ∀ j l : J, ρ.matrix (i,j) (k,l) = 0) :
    0 ≤ conditionalEntropy ρ := by
  let W : Matrix (I × J × I) (I × J) ℂ := Matrix.of fun x y =>
    if (y.1,y.2,y.1) = x then 1 else 0
  have hw : Wᴴ * W = 1 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [W,Matrix.mul_apply,one_apply,eq_comm,and_comm]
  let σ : Density (I × J × I) :=
    ⟨W * ρ.matrix * Wᴴ,ρ.positive.mul_mul_conjTranspose_same W,by
      rw [trace_mul_comm,← Matrix.mul_assoc,hw,Matrix.one_mul,ρ.normalized]⟩
  have he : vonEntropy σ = vonEntropy ρ :=
    entropy_swap_factors σ ρ (W * ρ.matrix) Wᴴ rfl (by rw [← Matrix.mul_assoc,hw,Matrix.one_mul])
  have entry (i : I) (j : J) (a k : I) (l : J) (b : I) :
      σ.matrix (i,j,a) (k,l,b) = if i = a ∧ k = b then ρ.matrix (i,j) (k,l) else 0 := by
    change (W * ρ.matrix * Wᴴ) _ _ = _
    simp [Matrix.mul_apply,W,Fintype.sum_prod_type,ite_and,apply_ite (starRingEnd ℂ)]
    split_ifs <;> rfl
  have hab : pairAB σ = ρ := by
    apply density_ext
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [pairAB,marginalA_entry]
    change (∑ a, σ.matrix (i,j,a) (k,l,a)) = _
    by_cases h : i = k
    · subst k
      simp [entry]
    · simp [entry,hc i k h]
  have hbc : marginalB σ = relabel (Equiv.prodComm J I) ρ := by
    apply density_ext
    ext ⟨j,i⟩ ⟨l,k⟩
    rw [marginalB_entry]
    change _ = ρ.matrix (i,j) (k,l)
    by_cases h : i = k
    · subst k
      simp [entry]
    · rw [hc i k h]
      apply sum_eq_zero
      intro a _
      rw [entry,if_neg (by rintro ⟨rfl,rfl⟩; contradiction)]
  have hb := pairAB_B σ
  rw [hab] at hb
  have h := strong_subadditivity σ
  rw [hab,hbc,relabel_entropy,he,← hb] at h
  unfold conditionalEntropy
  linarith

variable [Nonempty I] {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (s : ModularModel M H) (a : LabelPartition I M) (p : I → ℝ)
  (hp : ∀ i, inner ℂ s.ξ (s.act (a.atom i) s.ξ) = (p i : ℂ))

include hp in
theorem label_site_entropy :
    matrixSiteEntropy (modularPair s) (labelChannel a) = spectralSum p := by
  let u := labelChannel a
  apply entropy_of_charpoly
  apply congrArg Matrix.charpoly
  ext i j
  have he := pairing_left (modularPair s) u u (single j i 1)
  simp only [trace_mul_single,MulOpposite.op_one,one_smul] at he
  rw [he,diagonal_apply]
  unfold u
  rw [label_single]
  by_cases h : j = i
  · subst j
    simp [modular_formula,s.one,s.fixed,hp]
  · simp [h,Ne.symm h]

include hp in
theorem label_minimum (hr : ∀ i, s.J (s.act (star (a.atom i)) s.ξ) = s.act (a.atom i) s.ξ) :
    IsLeast (sumTestValues (modularPair s) (labelChannel a)) 0 := by
  rw [sum_tests_eq]
  constructor
  · refine ⟨I,inferInstance,inferInstance,inferInstance,labelChannel a,?_⟩
    rw [joint_conditional_difference _ (modular_symmetry s),
      label_entropy s _ _ a.atom a.atom id p (label_single a) (label_single a) hr a.ortho hp,
      label_site_entropy s a p hp,sub_self]
  · rintro x ⟨γ,fg,dg,ng,v,rfl⟩
    apply classical_conditional_nonneg
    intro i k h j l
    change (modularPair s).form (labelChannel a (single k i 1)) (v (single j l 1)) = 0
    rw [label_single,if_neg (Ne.symm h),map_zero]
    rfl

variable {ι : Type} [DecidableEq ι] [Fintype ι]
local notation "D" => Finset (FreeGroup ι)

theorem partition_value {δ : D → Type} [∀ A, Fintype (δ A)] [∀ A, DecidableEq (δ A)]
    [∀ A, Nonempty (δ A)] (b : ∀ A, LabelPartition (δ A) M) (w : ∀ A, δ A → ℝ)
    (hw : ∀ A i, inner ℂ s.ξ (s.act ((b A).atom i) s.ξ) = (w A i : ℂ))
    (hr : ∀ A i, s.J (s.act (star ((b A).atom i)) s.ξ) = s.act ((b A).atom i) s.ξ) :
    let h := fun A => matrixSiteEntropy (modularPair s) (labelChannel (b A))
    let c := fun A => sInf (sumTestValues (modularPair s) (labelChannel (b A)))
    leftRightValue h c h c = some (f (ι := ι) (fun A => spectralSum (w A))) := by
  intro h c
  have hc : c = fun _ => 0 :=
    funext fun A => (label_minimum s (b A) (w A) (hw A) (hr A)).csInf_eq
  have hh : h = fun A => spectralSum (w A) :=
    funext fun A => label_site_entropy s (b A) (w A) (hw A)
  rw [commutative_recovery h c hc,hh]

end
end Entropy
