import Entropy.Matrix.TransferCoefficients

namespace Entropy
open Matrix Finset
noncomputable section
variable {T : AlgebraData} {I : Type} [Fintype I] [DecidableEq I]
  (j : Matrix I I ℂ →⋆ₐ[ℂ] T) (ω : T →L[ℂ] ℂ) (q : I → ℂ)

def sliceEntry (i k l m : I) (b : T) :=
  ω (j (single k i 1) * b * j (single l m 1))

theorem slice_pure (i k l m a b : I) (y : T)
    (hc : ∀ x, Commute y (j x))
    (hp : ∀ u v, ω (j (single u v 1) * y) = (if u = v then q u else 0) * ω y) :
    sliceEntry j ω i k l m (j (single a b 1) * y) =
      (if k = m then q k else 0) * (if i = a ∧ b = l then ω y else 0) := by
  unfold sliceEntry
  rw [← mul_assoc,mul_assoc _ y,(hc _).eq,← mul_assoc,← map_mul,← map_mul]
  by_cases h : i = a
  · subst a
    rw [single_mul_single_same,one_mul]
    by_cases e : b = l
    · subst b
      rw [single_mul_single_same,one_mul,hp,if_pos (show i = i ∧ l = l from ⟨rfl,rfl⟩)]
    · rw [single_mul_single_of_ne (1 : ℂ) k b l e]
      simp [e]
  · rw [single_mul_single_of_ne (1 : ℂ) k i a h]
    simp [h]

def separatedWords : Set T :=
  {z | ∃ (a b : I) (y : T), z = j (single a b 1) * y ∧
    (∀ x, Commute y (j x)) ∧
    (∀ u v, ω (j (single u v 1) * y) = (if u = v then q u else 0) * ω y)}

theorem slice_identity (hd : Dense (Submodule.span ℂ (separatedWords j ω q) : Set T))
    (i k l m o : I) (x : T) :
    q o * sliceEntry j ω i k l m x =
      (if k = m then q k else 0) * sliceEntry j ω i o l o x := by
  refine hd.denseRange_val.induction_on (p := fun z =>
    q o * sliceEntry j ω i k l m z =
      (if k = m then q k else 0) * sliceEntry j ω i o l o z) x (isClosed_eq ?_ ?_) ?_
  · unfold sliceEntry; fun_prop
  · unfold sliceEntry; fun_prop
  · rintro ⟨z,hz⟩
    dsimp only
    change z ∈ Submodule.span ℂ (separatedWords j ω q) at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,b,y,rfl,hc,hp⟩ := hz
      rw [slice_pure j ω q _ _ _ _ _ _ y hc hp,slice_pure j ω q _ _ _ _ _ _ y hc hp,if_pos rfl]
      ring
    | zero => simp [sliceEntry]
    | add x y _ _ hx hy =>
      have he (r s : I) : sliceEntry j ω i r l s (x+y) =
          sliceEntry j ω i r l s x + sliceEntry j ω i r l s y := by
        simp [sliceEntry,mul_add,add_mul]
      rw [he,he,mul_add,mul_add,hx,hy]
    | smul c x _ hx =>
      have he (r s : I) : sliceEntry j ω i r l s (c • x) = c * sliceEntry j ω i r l s x := by
        simp [sliceEntry]
      rw [he,he,mul_left_comm,hx,mul_left_comm]

end
end Entropy
