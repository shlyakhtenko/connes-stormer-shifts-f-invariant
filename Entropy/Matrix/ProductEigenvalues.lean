import Entropy.Matrix.Bernoulli
import Entropy.Matrix.LabelTransfer
import Entropy.Matrix.FiniteSiteLaw

namespace Entropy
open Matrix Finset Real MeasureTheory
noncomputable section
variable {G I : Type} [Fintype I] [DecidableEq I] (q : I → ℝ) (A : Finset G)

def productEigenvalue (w : Config A I) := ∏ g : A, q (w g)

def eigenProfile (w : Config A I) (i : I) : Fin (A.card + 1) :=
  ⟨(univ.filter (fun g : A => w g = i)).card,by
    apply Nat.lt_succ_of_le
    simpa using card_le_univ (univ.filter (fun g : A => w g = i))⟩

variable [DecidableEq G]

def productSpectrum := univ.image (productEigenvalue q A)

def eigenLabel (w : Config A I) : ↥(productSpectrum q A) :=
  ⟨productEigenvalue q A w,mem_image_of_mem _ (mem_univ w)⟩

def eigenLaw (x : ↥(productSpectrum q A)) :=
  ∑ w, if eigenLabel q A w = x then productEigenvalue q A w else 0

def eigenEntropy := spectralSum (eigenLaw q A)

omit [DecidableEq G] in
theorem profile_product (w : Config A I) :
    productEigenvalue q A w = ∏ i, q i ^ (eigenProfile A w i).val := by
  unfold productEigenvalue
  rw [← prod_fiberwise univ w]
  apply prod_congr rfl
  intro i _
  refine Eq.trans (prod_congr rfl (g := fun _ => q i) ?_) ?_
  · intro g hg
    rw [(mem_filter.mp hg).2]
  · rw [prod_const]; rfl

theorem product_spectrum_bound :
    Fintype.card ↥(productSpectrum q A) ≤ (A.card + 1) ^ Fintype.card I := by
  let f := fun x : I → Fin (A.card + 1) => ∏ i, q i ^ (x i).val
  have h : productSpectrum q A ⊆ univ.image f := by
    intro t ht
    obtain ⟨w,_,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨eigenProfile A w,mem_univ _,(profile_product q A w).symm⟩
  rw [Fintype.card_coe]
  exact (card_le_card h).trans (card_image_le.trans (by simp))

omit [DecidableEq I] in
theorem product_mass_total (ht : ∑ i, q i = 1) :
    ∑ w, productEigenvalue q A w = 1 := by
  simpa [productEigenvalue,ht] using (Fintype.prod_sum fun _ : A => q).symm

theorem eigen_entropy_bound (hq : ∀ i, 0 ≤ q i) (ht : ∑ i, q i = 1) :
    0 ≤ eigenEntropy q A ∧ eigenEntropy q A ≤ Fintype.card I * log (A.card + 1) := by
  have hp (x) : 0 ≤ eigenLaw q A x := by
    unfold eigenLaw
    apply sum_nonneg
    intro w _
    split
    · exact prod_nonneg fun _ _ => hq _
    · exact le_rfl
  have he : ∑ x, eigenLaw q A x = 1 := by
    unfold eigenLaw
    simp_rw [← sum_filter]
    rw [sum_fiberwise,product_mass_total q A ht]
  refine ⟨spectral_nonneg hp he,(spectral_upper hp he).trans ?_⟩
  have hc : 0 < Fintype.card ↥(productSpectrum q A) := by
    by_contra! h
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at he
  have h := Real.log_le_log (by exact_mod_cast hc : 0 < (Fintype.card ↥(productSpectrum q A) : ℝ))
    (Nat.cast_le (α := ℝ) |>.mpr (product_spectrum_bound q A))
  simpa [Real.log_pow] using h

end
end Entropy
