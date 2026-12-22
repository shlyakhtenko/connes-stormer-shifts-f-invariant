import Entropy.Matrix.ModuleVariationalFrame
namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (B : VonNeumannAlgebra H) (ξ : H)
  (ht : ∀ a ∈ B, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen B ξ t x →
      vecForm ξ (a*x) = vecForm ξ (x*a)) → a ∈ stateCentralizer B ξ)

include ht in
theorem module_orbit_central {a : H →L[ℂ] H} (ha : a ∈ B) :
    a ∈ stateCentralizer B ξ ↔ a ξ ∈ vectorOrbit (stateCentralizer B ξ) ξ := by
  refine ⟨fun h => orbit_invariant ξ h (orbit_self ξ _),fun h => ht a ha ?_⟩
  intro t hn x hx
  rw [hx.2 a ha]
  by_cases h₁ : t = 1
  · simp [h₁]
  have hz : ⟪ξ,x (a ξ)⟫_ℂ = 0 := by
    let C := stateCentralizer B ξ
    refine closure_minimal (s := Set.range (fun c : C.toStarSubalgebra => c.val ξ))
      (t := {z | ⟪ξ,x z⟫_ℂ = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) h
    rintro _ ⟨c,rfl⟩
    obtain ⟨hc,he⟩ := (stateCentralizer_iff B ξ _).mp c.property
    have hh := hx.2 _ hc
    change ⟪ξ,x (c.val ξ)⟫_ℂ = (t:ℂ) * ⟪ξ,c.val (x ξ)⟫_ℂ at hh
    rw [he x hx.1] at hh
    have hzero := sub_eq_zero.mpr hh
    rw [← one_sub_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr (Ne.symm (show (t:ℂ) ≠ 1 by exact_mod_cast h₁)))
  have hh := hx.2 a ha
  change vecForm ξ (x*a) = _ at hh
  have hzero : vecForm ξ (x*a) = 0 := hz
  rw [hzero] at hh
  have h' := (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast hn)
  rw [h',mul_zero]

variable [Fintype ι] (V : ι → H →L[ℂ] K)
  (hV : ∀ z, ∑ i, V i ((V i).adjoint z) = z)
  (L : Submodule ℂ K)
  (hl : ∀ i z, z ∈ vectorOrbit (stateCentralizer B ξ) ξ → V i z ∈ L)
  (hr : ∀ i z, z ∈ L → (V i).adjoint z ∈ vectorOrbit (stateCentralizer B ξ) ξ)

include ht hV hl hr in
theorem module_frame_orbit (y : K →L[ℂ] K) (hy : ∀ i j, frameEntry V i j y ∈ B) :
    (∀ i j, frameEntry V i j y ∈ stateCentralizer B ξ) ↔ ∀ z ∈ L, y z ∈ L := by
  constructor
  · intro h z hz
    rw [← hV z,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [← hV (y _)]
    apply Submodule.sum_mem
    intro i _
    exact hl i _ (orbit_invariant ξ (h i j) (hr j z hz))
  intro h i j
  apply (module_orbit_central B ξ ht (hy i j)).mpr
  exact hr i _ (h _ (hl j _ (orbit_self ξ _)))
end
end Entropy
