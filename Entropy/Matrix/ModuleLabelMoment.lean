import Entropy.Matrix.ModuleLabelCluster
import Entropy.Matrix.ModuleLabelEntropy
namespace Entropy
open VonNeumannAlgebra Filter Set Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] {N C : VonNeumannAlgebra H}
  {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {e : H →L[ℂ] H} {t : ℝ}

structure ModuleLabelTrace (N C : VonNeumannAlgebra H) (T : (H →L[ℂ] H) →ₗ[ℝ] ℝ)
    (e : H →L[ℂ] H) (t : ℝ) (U : G →* (H ≃ₗᵢ[ℂ] H)) : Prop where
  sub : C ≤ N
  abelian : C ≤ C.commutant
  maximal : ∀ x ∈ N, x ∈ C.commutant → x ∈ C
  mem : e ∈ N
  proj : star e * e = e
  pos : 0 < t
  unit : ∀ c : ℂ, T (c • (1 : H →L[ℂ] H)) = c.re * t
  standard : ∀ c : ℂ, T (c • e) = c.re
  mono : Monotone T
  faithful : ∀ x ∈ N, T (x * star x) = 0 → x = 0
  trace : ∀ x ∈ N, ∀ y ∈ N, T (x*y) = T (y*x)
  normal : moduleTraceNormal N T
  stable : ∀ g x, x ∈ C ↔ (U g).conjStarAlgEquiv x ∈ C
  invariant : ∀ g x, x ∈ N → T ((U g).conjStarAlgEquiv x) = T x
  fixed : ∀ g, (U g).conjStarAlgEquiv e = e
  ergodic : ∀ x ∈ C, (∀ g, (U g).conjStarAlgEquiv x = x) →
    ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

variable {U : G →* (H ≃ₗᵢ[ℂ] H)} (m : ModuleLabelTrace N C T e t U)

include m in
theorem module_label_scalar (z : H →L[ℂ] H) (hz : z ∈ C)
    (ht : ∀ b ∈ C, T (z*b) = T (e*b)) : T (z*e) = t⁻¹ := by
  have hf (g : G) : (U g).conjStarAlgEquiv z = z := by
    let θ := (U g).conjStarAlgEquiv
    have hd : θ z - z ∈ C := C.sub_mem ((m.stable g z).mp hz) hz
    have he (b : H →L[ℂ] H) (hb : b ∈ C) : T ((θ z-z)*b) = 0 := by
      obtain ⟨y,rfl⟩ := θ.surjective b
      have hy := (m.stable g y).mpr hb
      change T ((θ z-z)*θ y) = 0
      rw [sub_mul,map_sub,← map_mul,ht (θ y) hb]
      have hi : T (θ (z*y)) = T (z*y) := m.invariant g _ (m.sub (C.mul_mem hz hy))
      have hj : T (θ (e*y)) = T (e*y) := m.invariant g _ (N.mul_mem m.mem (m.sub hy))
      rw [map_mul,show θ e = e from m.fixed g] at hj
      rw [hi,ht _ hy,hj,sub_self]
    exact sub_eq_zero.mp (m.faithful _ (m.sub hd) (he _ (C.toStarSubalgebra.star_mem' hd)))
  obtain ⟨c,rfl⟩ := m.ergodic z hz hf
  have hv := ht 1 C.one_mem
  have he : T e = 1 := by simpa using m.standard 1
  rw [mul_one,mul_one,m.unit,he] at hv
  rw [smul_mul_assoc,one_mul,m.standard]
  exact (eq_inv_of_mul_eq_one_left hv)

include m in
theorem module_label_moment {J : Type} [Preorder J]
    {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (Q : ∀ j, LabelPartition (I j) (operatorData H))
    (hm : Monotone (fun j => partitionAlgebra (Q j)))
    (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C) :
    Tendsto (fun j => T (operatorPinch (Q j) e * operatorPinch (Q j) e)) atTop (𝓝 t⁻¹) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro F hf
  obtain ⟨z,hz,ht,hl⟩ := module_label_cluster N C T m.trace Q hm hs m.sub m.abelian
    m.maximal e m.mem m.normal F hf
  rwa [module_label_scalar m z hz ht] at hl

include m in
theorem module_label_entropy {J : Type} [Preorder J]
    {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (Q : ∀ j, LabelPartition (I j) (operatorData H))
    (hm : Monotone (fun j => partitionAlgebra (Q j)))
    (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C) :
    Tendsto (fun j => T (cfc Real.negMulLog (operatorPinch (Q j) e))) atTop (𝓝 (Real.log t)) := by
  refine module_label_limit (N := operatorData H) T m.mono m.pos ?_
    (fun j => operatorPinch (Q j) e) ?_ ?_ (module_label_moment m Q hm hs)
  · simpa using m.unit 1
  · intro j
    apply Finset.sum_nonneg
    intro i _
    have h := star_mul_self_nonneg (e * projectionAtom (Q j) i)
    rwa [star_mul,projection_adjoint,← mul_assoc,mul_assoc _ (star e),m.proj] at h
  intro j
  have hl : partitionAlgebra (Q j) ≤ C := by rw [← hs]; exact le_sSup (mem_range_self j)
  have he := module_pinch_test N T m.trace (Q j) (hl.trans m.sub) e 1 m.mem N.one_mem
    (partitionAlgebra (Q j)).commutant.one_mem
  simpa using he.trans (by simpa using m.standard 1 : T (e*1) = 1)
end
end Entropy
