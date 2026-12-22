import Entropy.Matrix.ReferenceIntegral

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable {J : Type} [Fintype J] [DecidableEq J]
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor A g)
  (ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)

include hg in
theorem trace_on_factor (hp : ∀ Y, ψ (g Y) = siteTrace J Y)
    (x y : H →L[ℂ] H) (hx : x ∈ A) (hy : y ∈ A) : ψ (x*y) = ψ (y*x) := by
  obtain ⟨X,rfl⟩ := (hg _).mp hx
  obtain ⟨Y,rfl⟩ := (hg _).mp hy
  rw [← map_mul,← map_mul,hp,hp]
  simp only [siteTrace,LinearMap.coe_mk,AddHom.coe_mk,Matrix.trace_mul_comm X Y]

include hf in
theorem trace_unit_unique [Nonempty I]
    (hp : ∀ x y, x ∈ A → y ∈ A → ψ (x*y) = ψ (y*x)) (i j : I) :
    ψ (siteUnit f i j) = siteTrace I (single i j 1) * ψ 1 := by
  have hu (a b c d : I) := hp _ _ (unit_mem_factor f hf a b) (unit_mem_factor f hf c d)
  by_cases he : i = j
  · subst j
    have hh (k : I) := hu i k k i
    simp only [site_unit_mul,if_true] at hh
    have hs := Finset.sum_congr (s₁ := univ) rfl (fun k _ => hh k)
    rw [sum_const,card_univ,nsmul_eq_mul,← map_sum,site_unit_sum] at hs
    rw [← hs]
    simp [siteTrace,Fintype.card_ne_zero]
  · have hh := hu i i i j
    rw [site_unit_mul,site_unit_mul,if_pos rfl,if_neg (Ne.symm he),map_zero] at hh
    simp [hh,siteTrace,trace_single_eq_of_ne i j _ he]

include hf hg in
theorem divergence_coordinates [Nonempty I] [Nonempty J] (v : H) (hv : ‖v‖ = 1) :
    siteDivergence f v A = siteDivergence g v A := by
  obtain ⟨z,hz⟩ := trace_root J
  let φ := productForm g v z
  have hp (Y : Matrix J J ℂ) : φ (g Y) = siteTrace J Y := by
    simpa [φ,vecForm_one v hv] using product_factorizes g hg
      (vn_commute_flip (show (⊥ : VonNeumannAlgebra H) ≤ A.commutant from bot_le))
        v z _ hz Y 1 (⊥ : VonNeumannAlgebra H).one_mem
  have hm : φ 1 = 1 := by simpa [trace_one_site] using hp 1
  have hh := trace_unit_unique f hf φ (trace_on_factor g hg φ hp)
  obtain ⟨w,hw⟩ := trace_root I
  have he (x : H →L[ℂ] H) (hx : x ∈ A) : productForm f v w x = φ x := by
    obtain ⟨X,rfl⟩ := (hf _).mp hx
    clear hx
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | h_std_basis i j c =>
      have ht : single i j c = c • single i j (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [ht,map_smul,map_smul,map_smul]
      have hu := product_on_unit f v w i j 1 (fun _ _ => Commute.one_left _)
      rw [mul_one,hw,vecForm_one v hv] at hu
      have hh' := hh i j
      rw [hm] at hh'
      rw [← hh'] at hu
      exact congrArg (c • ·) hu
  have hE (x : H →L[ℂ] H) (hx : x ∈ A) : traceEnergy f v x = traceEnergy g v x := by
    apply Complex.ofReal_injective
    rw [← trace_energy_form f v w hw,← trace_energy_form g v z hz]
    exact he _ (A.mul_mem (A.toStarSubalgebra.star_mem' hx) hx)
  have hi (t : ℝ) : siteInf f v A t = siteInf g v A t := by
    unfold siteInf
    congr 1
    apply Set.image_congr
    intro x hx
    rw [siteCost,siteCost,hE _ (A.toStarSubalgebra.star_mem' hx)]
  simp only [siteDivergence,siteKernel,hi]

end
end Entropy
