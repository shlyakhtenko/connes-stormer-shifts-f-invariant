import Entropy.Matrix.WeightedStar
import Entropy.Matrix.Separated

namespace Entropy
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
variable {G I : Type} (q : I → ℝ) (hq : ∀ i, q i ≠ 0)

def blockWeight {A : Finset G} (i : Config A I) := ∏ g : A, q (i g)

include hq in
theorem blockWeight_ne {A : Finset G} (i : Config A I) : blockWeight q i ≠ 0 :=
  prod_ne_zero_iff.mpr fun g _ => hq (i g)

variable [DecidableEq G]

theorem blockWeight_split {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C)
    (x : Config A I) (y : Config B I) :
    (blockWeight q (mergeConfig h e (x,y)) : ℂ) = (blockWeight q x : ℂ) * blockWeight q y := by
  simpa [blockWeight,configMass] using mass_split (fun i => (q i : ℂ)) h e x y

variable [DecidableEq I] [Fintype I] {T : AlgebraData} (s : SiteUnits G I T)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)

include hj in
theorem enlarge_single {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C)
    (i k : Config A I) (z : ℂ) :
    j C (∑ t : Config B I, single (mergeConfig h e (i,t)) (mergeConfig h e (k,t)) z) =
      j A (single i k z) := by
  have hu : ∑ t : Config B I, tensorWord s t t = 1 := by
    simp_rw [← hj]
    rw [← map_sum,sum_single_one,map_one]
  have hz (D : Finset G) (x y : Config D I) : j D (single x y z) = z • tensorWord s x y := by
    rw [← hj,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [map_sum]
  simp_rw [hz,word_split s h e]
  rw [← Finset.smul_sum,← Finset.mul_sum,hu,mul_one]

theorem weightedStar_sum {K L : Type} (d : K → ℝ) (U : Finset L) (f : L → Matrix K K ℂ) :
    weightedStar d (∑ t ∈ U, f t) = ∑ t ∈ U, weightedStar d (f t) := by
  classical
  induction U using Finset.induction_on with
  | empty => ext; simp [weightedStar]
  | insert a U ha ih => rw [sum_insert ha,sum_insert ha,weightedStar_add,ih]

include hq hj in
theorem enlarge_weighted {A C : Finset G} (hac : A ⊆ C) (X : Matrix (Config A I) (Config A I) ℂ) :
    ∃ Y, j C Y = j A X ∧ j C (weightedStar (blockWeight q) Y) =
      j A (weightedStar (blockWeight q) X) := by
  let B := C \ A
  have h : Disjoint A B := disjoint_sdiff
  have e : A ∪ B = C := union_sdiff_of_subset hac
  induction X using Matrix.induction_on' with
  | h_zero =>
    have hz (D : Finset G) : weightedStar (blockWeight q) (0 : Matrix (Config D I) _ ℂ) = 0 := by
      ext; simp [weightedStar]
    exact ⟨0,by simp,by simp [hz]⟩
  | h_add x y hx hy =>
    obtain ⟨u,hu,hu'⟩ := hx
    obtain ⟨v,hv,hv'⟩ := hy
    exact ⟨u+v,by simp [hu,hv],by simp [weightedStar_add,hu',hv']⟩
  | h_std_basis i k z =>
    refine ⟨_,enlarge_single s j hj h e i k z,?_⟩
    have hr (t : Config B I) :
        (blockWeight q (mergeConfig h e (k,t)) : ℂ) / blockWeight q (mergeConfig h e (i,t)) =
          (blockWeight q k : ℂ) / blockWeight q i := by
      rw [blockWeight_split,blockWeight_split,mul_div_mul_right]
      exact_mod_cast blockWeight_ne q hq t
    rw [weightedStar_sum]
    simp_rw [weightedStar_single,hr]
    rw [← Finset.smul_sum,map_smul,enlarge_single s j hj h e,map_smul]

end
end Entropy
