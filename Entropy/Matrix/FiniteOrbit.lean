import Entropy.Matrix.NormalShift
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace Entropy
open scoped InnerProductSpace
open WithLp
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] {M : AlgebraData} (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))
local notation "K" => PiLp 2 (fun _ : I => H)

def amplify (a : H →L[ℂ] H) : K →L[ℂ] K where
  toFun v := toLp 2 (fun i => a (v i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  cont := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i => a.continuous.comp (PiLp.continuous_apply 2 _ i)

omit [CompleteSpace H] [Fintype I] in
theorem amplify_apply (a : H →L[ℂ] H) (v : K) (i : I) :
    amplify a v i = a (v i) := rfl

theorem amplify_inner (a : H →L[ℂ] H) (x y : K) :
    ⟪amplify a x,y⟫_ℂ = ⟪x,amplify (star a) y⟫_ℂ := by
  simp only [PiLp.inner_apply,amplify_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

def orbitMap (v : K) : M →ₗ[ℂ] K where
  toFun a := amplify (π a) v
  map_add' a b := by ext i; simp [amplify_apply]
  map_smul' c a := by ext i; simp [amplify_apply]

def closedOrbit (v : K) := (LinearMap.range (orbitMap π v)).topologicalClosure

instance orbitComplete (v : K) : CompleteSpace (closedOrbit π v) := by
  unfold closedOrbit
  infer_instance

theorem orbit_stable (v : K) (a : M) :
    Set.MapsTo (amplify (π a)) (closedOrbit π v : Set K) (closedOrbit π v : Set K) := by
  have h : Set.MapsTo (amplify (π a)) (LinearMap.range (orbitMap π v) : Set K)
      (LinearMap.range (orbitMap π v) : Set K) := by
    rintro _ ⟨b,rfl⟩
    refine ⟨a*b,?_⟩
    change amplify (π (a*b)) v = amplify (π a) (amplify (π b) v)
    rw [map_mul]
    rfl
  exact h.closure (amplify (π a)).continuous

theorem orbit_projection (v : K) (a : M) (w : K) :
    (closedOrbit π v).starProjection (amplify (π a) w) =
      amplify (π a) ((closedOrbit π v).starProjection w) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact orbit_stable π v a (Submodule.starProjection_apply_mem _ w)
  intro z hz
  rw [← map_sub,amplify_inner,← map_star]
  exact Submodule.starProjection_inner_eq_zero _ _ (orbit_stable π v _ hz)

variable [DecidableEq I]

def oneSlot (i : I) : H →L[ℂ] K :=
  let L : H →ₗ[ℂ] K := {
    toFun x := PiLp.single 2 i x
    map_add' x y := by ext j; by_cases h : j = i <;> simp [h]
    map_smul' c x := by ext j; by_cases h : j = i <;> simp [h] }
  L.mkContinuous 1 (fun x => by
    rw [one_mul]
    change ‖toLp 2 (Pi.single i x : I → H)‖ ≤ _
    exact (PiLp.norm_single 2 (fun _ : I => H) i x).le)

omit [CompleteSpace H] in
theorem slot_apply (i : I) (x : H) (j : I) :
    oneSlot i x j = if j = i then x else 0 := by
  change (Pi.single i x : I → H) j = _
  rw [Pi.single_apply]

omit [CompleteSpace H] in
theorem slot_amplify (a : H →L[ℂ] H) (i : I) (x : H) :
    oneSlot i (a x) = amplify a (oneSlot i x) := by
  ext j
  by_cases h : j = i <;> simp [amplify_apply,slot_apply,h]

omit [CompleteSpace H] in
theorem slot_sum (v : K) : ∑ i, oneSlot i (v i) = v := by
  ext j
  simp [slot_apply]

theorem orbit_entry (v : K) (i j : I) :
    ((PiLp.proj 2 _ i).comp ((closedOrbit π v).starProjection.comp (oneSlot j))) ∈
      representationCommutant π := by
  apply (commutant_iff π _).mpr
  intro a
  apply ContinuousLinearMap.ext
  intro x
  change π a ((closedOrbit π v).starProjection (oneSlot j x) i) =
    (closedOrbit π v).starProjection (oneSlot j (π a x)) i
  rw [slot_amplify,orbit_projection]
  rfl

theorem amplified_commutation (v : K) (a : H →L[ℂ] H) (ha : a ∈ normalClosure π)
    (w : K) : amplify a ((closedOrbit π v).starProjection w) =
      (closedOrbit π v).starProjection (amplify a w) := by
  change a ∈ ((representationCommutant π).commutant : Set (H →L[ℂ] H)) at ha
  rw [VonNeumannAlgebra.coe_commutant,Set.mem_centralizer_iff] at ha
  rw [← slot_sum w,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← slot_amplify]
  ext i
  exact congrArg (fun b : H →L[ℂ] H => b (w j)) (ha _ (orbit_entry π v i j)).symm

omit [DecidableEq I] in
theorem finite_vector_closure (v : K) (a : H →L[ℂ] H) (ha : a ∈ normalClosure π) :
    amplify a v ∈ closure (Set.range (fun x => amplify (π x) v)) := by
  classical
  have hv : v ∈ closedOrbit π v := by
    apply Submodule.le_topologicalClosure
    refine ⟨1,?_⟩
    change amplify (π 1) v = v
    rw [map_one]
    rfl
  have hh : (closedOrbit π v).starProjection v = v := by
    rwa [Submodule.starProjection_eq_self_iff]
  change amplify a v ∈ closedOrbit π v
  rw [← Submodule.starProjection_eq_self_iff,← amplified_commutation π v a ha,
    hh]

omit [DecidableEq I] in
theorem finite_vector_transfer (v : K) (a : H →L[ℂ] H) (ha : a ∈ normalClosure π)
    {p : K → Prop} (hp : IsClosed {w | p w}) (h : ∀ x, p (amplify (π x) v)) :
    p (amplify a v) :=
  closure_minimal (Set.range_subset_iff.mpr h) hp (finite_vector_closure π v a ha)

end
end Entropy
