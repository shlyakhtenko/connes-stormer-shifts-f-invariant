import Entropy.Matrix.NormalRight
import Entropy.Matrix.FullMirror

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000
variable {H K I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : AlgebraData} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
  (W : I → H →L[ℂ] K)


omit [CompleteSpace K] in
theorem commute_sites {G : Type} (P : G → VonNeumannAlgebra H) (A : Set G)
    (T : H →L[ℂ] H) (ht : ∀ x ∈ A, T ∈ (P x).commutant) :
    T ∈ (sitesJoin P A).commutant := by
  let C : VonNeumannAlgebra H := {
    toStarSubalgebra := StarSubalgebra.centralizer ℂ {T}
    centralizer_centralizer' := by simp }
  have h : sitesJoin P A ≤ C := by
    apply (sitesJoin_le P).mpr
    intro x hx b hb
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ rfl
    exact ⟨(mem_commutant_iff.mp (ht x hx) b hb).symm,
      (mem_commutant_iff.mp ((P x).commutant.toStarSubalgebra.star_mem' (ht x hx)) b hb).symm⟩
  refine mem_commutant_iff.mpr (fun b hb => ?_)
  exact ((StarSubalgebra.mem_centralizer_iff ℂ (s := {T})).mp (h hb) T rfl).1.symm

theorem compressed_commutation (hd : DenseRange (inducedSum (normalClosure π) W 1))
    (Φ : (normalClosure π).toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ha : ∀ a i z, Φ a (W i z) = W i (a.val z))
    (a : (normalClosure π).toStarSubalgebra) (T : K →L[ℂ] K)
    (ht : ∀ i j, Commute a.val ((W i).adjoint.comp (T.comp (W j)))) :
    T * Φ a = Φ a * T := by
  apply induced_ext (normalClosure π) W hd
  intro j y
  apply ext_inner_left ℂ
  refine induced_induction (normalClosure π) W hd
    (P := fun z => ⟪z,(T * Φ a) (W j y)⟫_ℂ = ⟪z,(Φ a * T) (W j y)⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (fun x y hx hy => by simp only [inner_add_left,hx,hy])
    (fun r x hx => by simp only [inner_smul_left,hx]) ?_
  intro i x
  have h := (ht i j).eq
  simp only [ContinuousLinearMap.mul_apply,ha]
  rw [← ContinuousLinearMap.adjoint_inner_left (Φ a),← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,ha,← ContinuousLinearMap.adjoint_inner_right (W i),
    ← ContinuousLinearMap.adjoint_inner_right (W i) ((star a).val x)]
  change _ = ⟪star a.val x,(W i).adjoint (T (W j y))⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun z => ⟪x,z⟫_ℂ) (DFunLike.congr_fun h.symm y)

theorem marginal_intertwiners {ξ : H} {Ω : K} (Z : NormalRealization π ρ ξ Ω)
    (hξ : DenseRange (fun a => π a ξ)) (D : I → K →L[ℂ] K)
    (hc : ∀ i a, Commute (Z.act a) (D i))
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ i, D i (ρ a Ω) = z} : Set K)) :
    ∃ B : I → H →L[ℂ] K, DenseRange (inducedSum (normalClosure π) B 1) ∧
      ∀ (a : (normalClosure π).toStarSubalgebra) i z, Z.act a (B i z) = B i (a.val z) := by
  obtain ⟨V,hV,hv⟩ := realization_vectors Z hξ
  let B : I → H →L[ℂ] K := fun i => (D i).comp V.toContinuousLinearMap
  refine ⟨B,?_,?_⟩
  · change Dense (LinearMap.range (inducedSum (normalClosure π) B 1) : Set K)
    rw [inducedSum,Finsupp.range_linearCombination]
    apply hd.mono
    apply Submodule.span_mono
    rintro _ ⟨a,i,rfl⟩
    refine ⟨(i,π a ξ),?_⟩
    change D i (V (π a ξ)) = _
    rw [hv]
  intro a i z
  refine hξ.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  change Z.act a (D i (V (π x ξ))) = D i (V (a.val (π x ξ)))
  rw [← ContinuousLinearMap.mul_apply,(hc i a).eq,ContinuousLinearMap.mul_apply]
  have e := hV (a * normalInclusion π x)
  rw [map_mul] at e
  have k : V (π x ξ) = Z.act (normalInclusion π x) Ω := hV (normalInclusion π x)
  rw [k]
  exact congrArg (D i) e.symm

end
end Entropy
