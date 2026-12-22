import Entropy.Matrix.DirectedOrbitApprox

namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I] {M : AlgebraData}
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)

theorem orbit_commutant (x : M) (hx : commutesOrbit α P x) :
    ρ x ∈ (leftOrbit ρ α P).commutant := by
  apply (partition_commutant (leftBlock ρ α P) _ rfl _).mpr
  intro A i
  have h : Commute (orbitWord α P A i) x := by
    unfold orbitWord tensorWord
    symm
    apply noncommProd_commute
    intro g hg
    rw [wordEntry,dif_pos hg]
    exact hx g _
  exact (h.map ρ).eq

theorem orbit_abelian : leftOrbit ρ α P ≤ (leftOrbit ρ α P).commutant := by
  apply sSup_le
  rintro _ ⟨A,rfl⟩
  apply partition_le
  intro i
  apply orbit_commutant
  intro g k
  unfold orbitWord tensorWord
  symm
  apply noncommProd_commute
  intro h hh
  rw [wordEntry,dif_pos hh]
  exact P.compatible g h _ _

theorem orbit_approx (v : H) {x : M} (hx : ρ x ∈ leftOrbit ρ α P)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (A : Finset (FreeGroup ι)) (c : Config A I → ℂ),
      let y := ∑ w, c w • orbitWord α P A w
      (vecForm v (ρ (star (x-y) * (x-y)))).re < ε := by
  obtain ⟨A,a,ha,h⟩ := directed_vector_approx _ (left_refines ρ α P) v hx
    (Real.sqrt ε) (Real.sqrt_pos.mpr he)
  obtain ⟨u,rfl⟩ := (finite_representation_closed
    (M := sumAlgebra (fun _ : Config A I => Unit)) (labelHom (leftBlock ρ α P A)) a).mp ha
  refine ⟨A,fun w => u w () (),?_⟩
  let y := ∑ w, u w () () • orbitWord α P A w
  have hy : ρ y = labelHom (leftBlock ρ α P A) u := by
    unfold y
    rw [map_sum]
    simp only [map_smul]
    rfl
  change (vecForm v (ρ (star (x-y) * (x-y)))).re < ε
  rw [map_mul,map_star,map_sub,hy]
  let z := ρ x - (show H →L[ℂ] H from labelHom (leftBlock ρ α P A) u)
  change (⟪v,star z (z v)⟫_ℂ).re < ε
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have hn : ‖z v‖ ^ 2 < ε := (Real.lt_sqrt (norm_nonneg _)).mp h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)] at hn
  exact hn

variable (N : VonNeumannAlgebra H) (v : H)
  (hr : ∀ a, ρ a ∈ stateCentralizer N v)

include hr in
theorem generates_iff_maximal (hd : oppositeCyclic N v) (hi : Function.Injective ρ)
    (ho : ∀ x ∈ stateCentralizer N v, ∃ a, ρ a = x) :
    generatesMASA α (fun a => vecForm v (ρ a)) P ↔
      ∀ x ∈ stateCentralizer N v, x ∈ (leftOrbit ρ α P).commutant → x ∈ leftOrbit ρ α P := by
  refine ⟨left_maximal ρ α P N v hr hd hi ho,fun h => ⟨?_,?_⟩⟩
  · intro x y hx hy
    apply hi
    rw [map_mul,map_mul]
    exact mem_commutant_iff.mp (orbit_commutant ρ α P y hy) _
      (h _ (hr x) (orbit_commutant ρ α P x hx))
  intro x hx
  exact orbit_approx ρ α P v (h _ (hr x) (orbit_commutant ρ α P x hx))

end
end Entropy
