import Entropy.Matrix.BinaryBlockEntropy
import Entropy.Matrix.OffsetOneEntry
import Entropy.Matrix.LineBlocking
import Entropy.Matrix.LineConditional
namespace Entropy
open Matrix Real
noncomputable section
set_option maxHeartbeats 1200000
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J] [Nonempty K]
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (u : Channel (fullMatrix I) M) (v : Channel (fullMatrix K) M)
  (e : Option I ≃ K) (x : ℝ)
  (hv : ∀ a b, v (single (e a) (e b) 1) =
    x • blankEntry True (fun i j => u (single i j 1)) a b +
    (1 - x) • blankEntry False (fun i j => u (single i j 1)) a b)

def flagIndex (e : Option I ≃ K) : (I × J) ⊕ J ≃ K × J where
  toFun := Sum.elim (fun ij => (e (some ij.1),ij.2)) (fun j => (e none,j))
  invFun z := match e.symm z.1 with
    | none => .inr z.2
    | some i => .inl (i,z.2)
  left_inv := by rintro (⟨i,j⟩|j) <;> simp
  right_inv := by
    rintro ⟨k,j⟩
    obtain ⟨a,rfl⟩ := e.surjective k
    cases a <;> simp

include hv in
theorem flagged_conditional (w : Channel (fullMatrix J) M) :
    conditionalEntropy (jointDensity p v w) =
      negMulLog x + negMulLog (1-x) + x * conditionalEntropy (jointDensity p u w) := by
  let ρ := jointDensity p v w
  let σ := jointDensity p u w
  have hb (a b : J) : (marginalB σ).matrix a b = p.form 1 (w (single a b 1)) := by
    simpa [σ,trace_mul_single] using pairing_right p u w (single a b 1)
  have hbe : marginalB ρ = marginalB σ := by
    apply density_ext
    ext a b
    rw [hb]
    simpa [ρ,trace_mul_single] using pairing_right p v w (single a b 1)
  have h (a b : Option I) (i j : J) : ρ.matrix (e a,i) (e b,j) =
      p.form (v (single (e b) (e a) 1)) (w (single i j 1)) := rfl
  change vonEntropy ρ - vonEntropy (marginalB ρ) = _ + x * (vonEntropy σ - vonEntropy (marginalB σ))
  rw [hbe,binary_block_entropy ρ σ (marginalB σ) x (flagIndex e)]
  · ring
  · rintro ⟨a,i⟩ ⟨b,j⟩
    change ρ.matrix (e (some a),i) (e (some b),j) = _
    rw [h,hv]
    simp only [blankEntry,if_true,if_false,smul_zero,add_zero,← Complex.coe_smul,map_smul,
      LinearMap.smul_apply,smul_eq_mul]
    rfl
  · intro i j
    change ρ.matrix (e none,i) (e none,j) = _
    rw [h,hv,hb]
    simp [blankEntry,← Complex.coe_smul]
  · rintro ⟨a,i⟩ j
    change ρ.matrix (e (some a),i) (e none,j) = _
    rw [h,hv]
    simp [blankEntry]
  · rintro i ⟨b,j⟩
    change ρ.matrix (e none,i) (e (some b),j) = _
    rw [h,hv]
    simp [blankEntry]

include hv in
theorem flagged_tests
    (hx : 0 < x) :
    sInf (matrixTestValues p v) ≤ negMulLog x + negMulLog (1-x) + x * sInf (matrixTestValues p u) := by
  rw [← sub_le_iff_le_add',← div_le_iff₀' hx]
  apply le_csInf
  · exact ⟨_,I,_,_,inferInstance,u,rfl⟩
  rintro _ ⟨γ,fg,dg,ng,w,rfl⟩
  rw [div_le_iff₀' hx,sub_le_iff_le_add']
  rw [← flagged_conditional p u v e x hv w]
  exact (line_test_bounds p v w).2
end
end Entropy
