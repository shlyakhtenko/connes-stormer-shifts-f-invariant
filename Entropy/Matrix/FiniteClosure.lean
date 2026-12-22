import Entropy.Matrix.FiniteOrbit
import Entropy.Matrix.SiteJoins

namespace Entropy
open WithLp
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : AlgebraData} [FiniteDimensional ℂ M] (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem finite_tuple_exact (a : H →L[ℂ] H) (ha : a ∈ normalClosure π)
    (S : Finset H) : ∃ x, ∀ v ∈ S, π x v = a v := by
  let w := toLp 2 (fun i : S => i.val)
  have he : amplify a w ∈ LinearMap.range (orbitMap π w) :=
    finite_vector_transfer π w a ha (p := fun y => y ∈ LinearMap.range (orbitMap π w))
      (Submodule.closed_of_finiteDimensional (LinearMap.range (orbitMap π w))) (fun x => ⟨x,rfl⟩)
  obtain ⟨x,hx⟩ := he
  exact ⟨x,fun v hv => congrArg (fun y : PiLp 2 (fun _ : S => H) => y ⟨v,hv⟩) hx⟩

theorem finite_representation_closed (a : H →L[ℂ] H) :
    a ∈ normalClosure π ↔ ∃ x, π x = a := by
  classical
  refine ⟨fun ha => ?_,?_⟩
  · let K (S : Finset H) := LinearMap.ker (orbitMap π (toLp 2 (fun i : S => i.val)))
    have hk (S : Finset H) (x : M) : x ∈ K S ↔ ∀ v ∈ S, π x v = 0 := by
      unfold K
      rw [LinearMap.mem_ker]
      constructor
      · exact fun h v hv => congrArg (fun y : PiLp 2 (fun _ : S => H) => y ⟨v,hv⟩) h
      · intro h
        ext i
        exact h i i.property
    let r := fun S => Module.finrank ℂ (K S)
    obtain ⟨_,⟨S,rfl⟩,hmin⟩ := (wellFounded_lt (α := ℕ)).has_min (Set.range r)
      ⟨_,∅,rfl⟩
    obtain ⟨x,hx⟩ := finite_tuple_exact π a ha S
    refine ⟨x,ContinuousLinearMap.ext fun v => ?_⟩
    let U := insert v S
    have he : K U = K S := by
      apply Submodule.eq_of_le_of_finrank_le
      · intro y hy
        exact (hk S y).mpr fun w hw => (hk U y).mp hy w (Finset.mem_insert_of_mem hw)
      · exact le_of_not_gt (hmin _ ⟨U,rfl⟩)
    obtain ⟨y,hy⟩ := finite_tuple_exact π a ha U
    have hxy : x - y ∈ K U := by
      rw [he,hk]
      intro w hw
      rw [map_sub,ContinuousLinearMap.sub_apply,hx w hw,hy w (Finset.mem_insert_of_mem hw),sub_self]
    have hz := (hk U _).mp hxy v (Finset.mem_insert_self _ _)
    rw [map_sub,ContinuousLinearMap.sub_apply,hy v (Finset.mem_insert_self _ _)] at hz
    exact sub_eq_zero.mp hz
  · rintro ⟨x,rfl⟩
    exact (normalInclusion π x).property

end
end Entropy
