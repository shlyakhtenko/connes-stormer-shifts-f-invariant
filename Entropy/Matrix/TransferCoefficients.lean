import Entropy.Matrix.FiniteOrbit
import Entropy.Matrix.Compression

namespace Entropy
open scoped InnerProductSpace
open WithLp Matrix
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : AlgebraData} (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem transfer_coefficient (x y u v : H) (c : ℂ)
    (he : ∀ b, ⟪x,π b y⟫_ℂ = c * ⟪u,π b v⟫_ℂ)
    (a : H →L[ℂ] H) (ha : a ∈ normalClosure π) :
    ⟪x,a y⟫_ℂ = c * ⟪u,a v⟫_ℂ := by
  let w : PiLp 2 (fun _ : Bool => H) := toLp 2 (fun b => if b then v else y)
  exact finite_vector_transfer π w a ha
    (p := fun z => ⟪x,z false⟫_ℂ = c * ⟪u,z true⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun b => he b)

variable {I : Type} [Fintype I] [DecidableEq I]
  (j : Matrix I I ℂ →⋆ₐ[ℂ] M) (ξ : H) (v : I → H)

def wordVector (i k : I) := π (j (single i k 1)) ξ

theorem word_compression_fixed
    (q : I → ℂ)
    (h : ∀ b i k l m, ⟪wordVector π j ξ i k,π b (wordVector π j ξ l m)⟫_ℂ =
      (if k = m then q k else 0) * ⟪v i,π b (v l)⟫_ℂ)
    (hr : ∀ X i l, ⟪v i,π (j X) (v l)⟫_ℂ = X i l)
    (a : H →L[ℂ] H) (ha : a ∈ normalClosure π)
    (X : Matrix I I ℂ) (hx : ∀ i l, X i l = ⟪v i,a (v l)⟫_ℂ) (Y Z : Matrix I I ℂ) :
    ⟪π (j Y) ξ,π (j X) (π (j Z) ξ)⟫_ℂ = ⟪π (j Y) ξ,a (π (j Z) ξ)⟫_ℂ := by
  have he (i k l m : I) :
      ⟪wordVector π j ξ i k,π (j X) (wordVector π j ξ l m)⟫_ℂ =
        ⟪wordVector π j ξ i k,a (wordVector π j ξ l m)⟫_ℂ := by
    rw [h,hr,hx]
    exact (transfer_coefficient π _ _ _ _ _ (fun b => h b i k l m) a ha).symm
  have hs (i k : I) (z : ℂ) : π (j (single i k z)) ξ = z • wordVector π j ξ i k := by
    unfold wordVector
    rw [← ContinuousLinearMap.smul_apply,← map_smul,← map_smul,
      Matrix.smul_single,smul_eq_mul,mul_one]
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB => simp only [map_add,ContinuousLinearMap.add_apply,inner_add_left,hA,hB]
  | h_std_basis i k c =>
    induction Z using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B hA hB => simp only [map_add,ContinuousLinearMap.add_apply,inner_add_right,hA,hB]
    | h_std_basis l m d =>
      rw [hs,hs,map_smul,map_smul,inner_smul_left,inner_smul_left,inner_smul_right,
        inner_smul_right,he]

end
end Entropy
