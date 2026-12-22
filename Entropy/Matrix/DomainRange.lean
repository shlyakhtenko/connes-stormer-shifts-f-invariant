import Entropy.Matrix.DomainBlock
import Entropy.Matrix.DomainJoint
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1400000
variable {I K : Type} [Fintype I] [DecidableEq I] {M : AlgebraData}

theorem domain_unit_induction (u : Channel (fullMatrix I) M) (P : M → Prop)
    (h₀ : P 0) (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (hu : ∀ i j, P (u (single i j 1))) (X : Matrix I I ℂ) : P (u X) := by
  induction X using Matrix.induction_on' with
  | h_zero => rwa [map_zero]
  | h_add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | h_std_basis i j z =>
    have hz : single i j z = z • single i j (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul]
    exact hs _ _ (hu _ _)

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
attribute [local instance] matrixCStar
def domainRange (u : Channel (fullMatrix I) M) := LinearMap.range u.cp.toLinearMap

theorem domain_range_mul (u : Channel (fullMatrix I) M) (r : I → K)
    (h : DomainBlock (fun i j => u (single i j 1)) r) (X Y : Matrix I I ℂ) :
    u X * u Y ∈ domainRange u := by
  let V := domainRange u
  have hh (i j k l : I) : u (single i j 1) * u (single k l 1) ∈ V := by
    by_cases hi : r i = r j
    · by_cases hk : r k = r l
      · rw [h.mul i j k l hi hk]
        split
        · exact ⟨_,rfl⟩
        exact V.zero_mem
      rw [h.van k l hk,mul_zero]
      exact V.zero_mem
    rw [h.van i j hi,zero_mul]
    exact V.zero_mem
  refine domain_unit_induction u (fun a => a * u Y ∈ V) (by dsimp only; rw [zero_mul]; exact V.zero_mem)
    (fun a b ha hb => by dsimp only; rw [add_mul]; exact V.add_mem ha hb)
    (fun c a ha => by dsimp only; rw [smul_mul_assoc]; exact V.smul_mem c ha) ?_ X
  intro i j
  exact domain_unit_induction u (fun a => u (single i j 1) * a ∈ V) (by dsimp only; rw [mul_zero]; exact V.zero_mem)
    (fun a b ha hb => by dsimp only; rw [mul_add]; exact V.add_mem ha hb)
    (fun c a ha => by dsimp only; rw [mul_smul_comm]; exact V.smul_mem c ha) (hh i j) Y

variable {G : Type} [DecidableEq G] {D : Finset G → Type}
  [∀ A, Fintype (D A)] [∀ A, DecidableEq (D A)] (u : ChannelFamily M D)

theorem domain_range_nested {A B : Finset G} (h : A ⊆ B) (X : Matrix (D A) (D A) ℂ) :
    u.ch A X ∈ domainRange (u.ch B) := by
  let V := domainRange (u.ch B)
  refine domain_unit_induction (u.ch A) (fun a => a ∈ V) V.zero_mem
    (fun _ _ => V.add_mem) (fun c _ => V.smul_mem c) ?_ X
  intro i j
  rw [← u.left (show Disjoint A (B \ A) from disjoint_sdiff) (union_sdiff_of_subset h)]
  exact V.sum_mem fun k _ => ⟨_,rfl⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))

def domainLocals : Set (H →L[ℂ] H) := {a | ∃ A X, π (u.ch A X) = a}

theorem domain_locals_mul {R : Finset G → Type} (r : ∀ A, D A → R A)
    (h : ∀ A, DomainBlock (fun i j => u.ch A (single i j 1)) (r A)) :
    ∀ x ∈ domainLocals u π, ∀ y ∈ domainLocals u π, x*y ∈ domainLocals u π := by
  rintro _ ⟨A,X,rfl⟩ _ ⟨B,Y,rfl⟩
  obtain ⟨Z,hz⟩ := domain_range_nested u (subset_union_left (s₂ := B)) X
  obtain ⟨W,hw⟩ := domain_range_nested u (subset_union_right (s₁ := A)) Y
  obtain ⟨Q,hq⟩ := domain_range_mul _ _ (h (A ∪ B)) Z W
  change u.ch _ Z = _ at hz
  change u.ch _ W = _ at hw
  change u.ch _ Q = _ at hq
  exact ⟨_,Q,by rw [hq,hz,hw,map_mul]⟩

theorem domain_locals_star : ∀ x ∈ domainLocals u π, star x ∈ domainLocals u π := by
  rintro _ ⟨A,X,rfl⟩
  exact ⟨A,star X,by rw [channel_star,map_star]⟩
end
end Entropy
