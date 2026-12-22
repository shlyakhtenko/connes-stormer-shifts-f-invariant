import Entropy.Matrix.PartitionChain

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


variable {J : Type} [Fintype J] [DecidableEq J]
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor A g)

include hf in
theorem factor_rank [Nonempty I] [Nontrivial H] :
    Module.finrank ℂ A.toStarSubalgebra = Fintype.card I * Fintype.card I := by
  let b := f.codRestrict A.toStarSubalgebra (fun x => (hf _).mpr ⟨x,rfl⟩)
  have hi : Function.Injective f := RingHom.injective f.toRingHom
  have hb : Function.Bijective b := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    intro a
    obtain ⟨x,h⟩ := (hf _).mp a.property
    exact ⟨x,Subtype.ext h⟩
  let e := StarAlgEquiv.ofBijective b hb
  rw [← e.toAlgEquiv.toLinearEquiv.finrank_eq,Module.finrank_matrix,Module.finrank_self,mul_one]

include hf hg in
theorem coordinate_card [Nonempty I] [Nonempty J] [Nontrivial H] : Fintype.card I = Fintype.card J := by
  have he := (factor_rank f hf).symm.trans (factor_rank g hg)
  nlinarith

variable [Nonempty I] [Nonempty J] (v : H) (hv : ‖v‖ = 1)
  (h : A ≤ N.commutant)

include hf hg h hv in
theorem same_conditional [Nontrivial H] : traceConditional f v A N = traceConditional g v A N := by
  obtain ⟨z,_,hz⟩ := trace_product g hg h v hv
  let ψ := productForm g v z
  obtain ⟨w,_,hw⟩ := trace_product f hf h v hv
  let φ := productForm f v w
  have he : ∀ x ∈ A ⊔ N, ψ x = φ x := by
    apply product_unique f hf h
    intro i k y hy
    let L : (H →L[ℂ] H) →ₗ[ℂ] ℂ := {
      toFun x := ψ (x*y)
      map_add' x b := by rw [add_mul,map_add]
      map_smul' c x := by rw [smul_mul_assoc,map_smul]; rfl }
    have ht (x b : H →L[ℂ] H) (hx : x ∈ A) (hb : b ∈ A) : L (x*b) = L (b*x) := by
      obtain ⟨X,rfl⟩ := (hg _).mp hx
      obtain ⟨Y,rfl⟩ := (hg _).mp hb
      change ψ (g X * g Y * y) = ψ (g Y * g X * y)
      rw [← map_mul,← map_mul]
      exact (hz _ y hy).trans (by
        rw [hz _ y hy]
        simp only [siteTrace,LinearMap.coe_mk,AddHom.coe_mk,Matrix.trace_mul_comm X Y])
    have hh : L 1 = vecForm v y := by
      change productForm g v z (1*y) = _
      simpa only [map_one,trace_one_site,one_mul] using hz 1 y hy
    have hu := trace_unit_unique f hf L ht i k
    rw [hh] at hu
    exact hu.trans (hw _ y hy).symm
  have hk := relative_kernel_congr v (A ⊔ N) ψ he
  have hi : relativeIntegral v (A ⊔ N) ψ = relativeIntegral v (A ⊔ N) φ := by
    rw [relativeIntegral,hk,relativeIntegral]
  rw [traceConditional,traceConditional,coordinate_card f hf g hg,
    ← (trace_reference_integral f hf v hv h φ hw).2,
    ← (trace_reference_integral g hg v hv h ψ hz).2,hi]

end
end Entropy
