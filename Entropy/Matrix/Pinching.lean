import Entropy.Matrix.FullCoordinates
import Entropy.Matrix.DirectSum

namespace Entropy
open Matrix Finset
noncomputable section
variable {F α : Type} [DecidableEq α] (r : F → α)

def pinch : Matrix F F ℂ →ₗ[ℂ] Matrix F F ℂ where
  toFun X := Matrix.of fun i j => if r i = r j then X i j else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

theorem pinch_entry (X : Matrix F F ℂ) (i j : F) :
    pinch r X i j = if r i = r j then X i j else 0 := rfl

theorem pinch_twice (X : Matrix F F ℂ) : pinch r (pinch r X) = pinch r X := by
  ext i j
  by_cases h : r i = r j <;> simp [pinch_entry,h]

theorem pinch_star (X : Matrix F F ℂ) : pinch r (star X) = star (pinch r X) := by
  ext i j
  by_cases h : r i = r j
  · simp [star_eq_conjTranspose,pinch_entry,h]
  · simp [star_eq_conjTranspose,pinch_entry,h,Ne.symm h]

variable [DecidableEq F]

theorem pinch_one : pinch r 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [pinch_entry,one_apply,h]

theorem pinch_single (i j : F) (z : ℂ) :
    pinch r (single i j z) = if r i = r j then single i j z else 0 := by
  ext k l
  rw [pinch_entry]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := h
    split <;> simp
  · split <;> split <;> simp_all

variable [Fintype F]

omit [DecidableEq F] in
theorem pinch_product {X Y : Matrix F F ℂ} (hX : pinch r X = X) (hY : pinch r Y = Y) :
    pinch r (X * Y) = X * Y := by
  ext i j
  rw [pinch_entry]
  split
  · rfl
  next h =>
    symm
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    rw [← hX,← hY,pinch_entry,pinch_entry]
    by_cases hk : r i = r k
    · rw [if_neg (show r k ≠ r j from fun t => h (hk.trans t)),mul_zero]
    · rw [if_neg hk,zero_mul]

variable {B : AlgebraData} (v : Channel (fullMatrix F) B)

def HasBlocks : Prop :=
  (∀ i j, r i ≠ r j → v (single i j 1) = 0) ∧
  ∀ i j k l, v (single i j 1) * v (single k l 1) =
    if j = k ∧ r i = r j then v (single i l 1) else 0

theorem pinch_preserves (h : HasBlocks r v) (X : Matrix F F ℂ) : v (pinch r X) = v X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B ha hb => rw [map_add,map_add,ha,hb,map_add]
  | h_std_basis i j z =>
    rw [pinch_single]
    split
    · rfl
    next he =>
      rw [map_zero]
      simpa [Matrix.smul_single,h.1 i j he] using (map_smul v.cp z (single i j 1)).symm

theorem pinch_multiply (h : HasBlocks r v) (X Y : Matrix F F ℂ) :
    v (pinch r X * Y) = v X * v Y := by
  have he (i j : F) (z : ℂ) : v (single i j z) = z • v (single i j 1) := by
    simpa [Matrix.smul_single] using map_smul v.cp z (single i j 1)
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B ha hb => rw [map_add,add_mul,map_add,ha,hb,map_add,add_mul]
  | h_std_basis i j z =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
    | h_std_basis k l w =>
      rw [pinch_single,he i j z,he k l w,smul_mul_assoc,mul_smul_comm,h.2]
      by_cases hij : r i = r j
      · rw [if_pos hij]
        by_cases hj : j = k
        · subst k
          rw [single_mul_single_same,he,if_pos ⟨rfl,hij⟩,smul_smul]
        · rw [single_mul_single_of_ne z i j k hj,map_zero,if_neg (fun t => hj t.1),
            smul_zero,smul_zero]
      · simp [hij]

abbrev PairsOf (r : F → α) := {ij : F × F // r ij.1 = r ij.2}

def unpackBlocks : (PairsOf r → ℂ) →ₗ[ℂ] Matrix F F ℂ where
  toFun f := Matrix.of fun i j => if h : r i = r j then f ⟨(i,j),h⟩ else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

omit [DecidableEq F] [Fintype F] in
theorem unpack_pinch (X : Matrix F F ℂ) :
    unpackBlocks r (fun i => X i.val.1 i.val.2) = pinch r X := by
  ext i j
  simp [unpackBlocks,pinch_entry]

theorem pinch_faithful [FiniteDimensional ℂ B] (h : HasBlocks r v)
    (hs : Function.Surjective v)
    (hd : Fintype.card (PairsOf r) = Module.finrank ℂ B)
    {X Y : Matrix F F ℂ} (he : v X = v Y) : pinch r X = pinch r Y := by
  let V : Matrix F F ℂ →ₗ[ℂ] B :=
    { toFun := v, map_add' := map_add v.cp, map_smul' := map_smul v.cp }
  let L := V.comp (unpackBlocks r)
  have hL (Z : Matrix F F ℂ) : L (fun i => Z i.val.1 i.val.2) = v Z := by
    change v (unpackBlocks r _) = _
    rw [unpack_pinch,pinch_preserves r v h]
  have hsur : Function.Surjective L := by
    intro y
    obtain ⟨Z,rfl⟩ := hs y
    exact ⟨_,hL Z⟩
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa using hd)).mpr hsur
  rw [← unpack_pinch,← unpack_pinch]
  exact congrArg (unpackBlocks r) (hi ((hL X).trans (he.trans (hL Y).symm)))

theorem pinch_section [FiniteDimensional ℂ B] (h : HasBlocks r v)
    (hs : Function.Surjective v)
    (hd : Fintype.card (PairsOf r) = Module.finrank ℂ B) :
    ∃ f : B →⋆ₐ[ℂ] Matrix F F ℂ, (∀ X, f (v X) = pinch r X) ∧ ∀ b, v (f b) = b := by
  choose q hq using (show ∀ y, ∃ x, v x = y from hs)
  let f := fun b => pinch r (q b)
  have hf (X) : f (v X) = pinch r X := pinch_faithful r v h hs hd (hq _)
  have lift (X) : v (f X) = X := (pinch_preserves r v h (q X)).trans (hq X)
  have fix (x) : pinch r (f x) = f x := pinch_twice r _
  refine ⟨{ toFun := f
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_
            map_star' := ?_ },hf,lift⟩
  · have ho := hf 1
    rwa [v.unital,pinch_one] at ho
  · intro x y
    have he := hf (f x * f y)
    have hm := pinch_multiply r v h (f x) (f y)
    rw [fix,lift,lift] at hm
    rwa [hm,pinch_product r (fix _) (fix _)] at he
  · have hz := hf 0
    rwa [map_zero,map_zero] at hz
  · intro x y
    have he := hf (f x + f y)
    rwa [map_add,lift,lift,map_add,fix,fix] at he
  · intro z
    have he := hf (z • (1 : Matrix F F ℂ))
    rw [map_smul,v.unital,map_smul,pinch_one] at he
    simpa only [Algebra.algebraMap_eq_smul_one] using he
  · intro x
    have he := hf (star (f x))
    rwa [channel_star,lift,pinch_star,fix] at he

end
end Entropy
