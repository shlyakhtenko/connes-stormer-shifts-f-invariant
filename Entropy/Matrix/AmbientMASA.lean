import Entropy.Matrix.EigenAverage

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open scoped ComplexConjugate
variable (N : VonNeumannAlgebra H) (v : H) {t : ℝ} {x : H →L[ℂ] H}

variable {J : Type} [Nonempty J] [Preorder J] [IsDirectedOrder J]
  {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (Q : ∀ j, LabelPartition (I j) (operatorData H))
  (C : VonNeumannAlgebra H)
  (hm : Monotone (fun j => partitionAlgebra (Q j)))
  (hs : sSup (Set.range (fun j => partitionAlgebra (Q j))) = C)
  (hc : C ≤ stateCentralizer N v)


variable (hmax : ∀ a ∈ stateCentralizer N v, a ∈ C.commutant → a ∈ C)

include hm hs hc hmax in
theorem masa_eigen_orthogonal (a : H →L[ℂ] H) (ha : a ∈ N) (ha' : a ∈ C.commutant)
    (ht : t ≠ 0) (ht' : t ≠ 1) (hx : stateEigen N v t x) : vecForm v (a*x) = 0 := by
  obtain ⟨z,hz,he,hp⟩ := average_eigen N v Q C hm hs hc hx
  obtain ⟨h₁,h₂⟩ := eigen_products N v ht hz
  have hstar := C.commutant.toStarSubalgebra.star_mem' he
  have h₃ := hmax _ h₁ (C.commutant.mul_mem hstar he)
  have h₄ := hmax _ h₂ (C.commutant.mul_mem he hstar)
  have hn := normal_of_commuting_products (x := z) (mem_commutant_iff.mp he _ h₃)
    (mem_commutant_iff.mp he _ h₄)
  have hzero := eigen_vanish N v ht' hz hn
  rw [← hp a ha ha']
  change ⟪v,a (z v)⟫_ℂ = 0
  simp [hzero]

include hm hs hc hmax in
theorem ambient_masa
    (hd : ∀ a ∈ N, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen N v t x →
      vecForm v (a*x) = vecForm v (x*a)) → a ∈ stateCentralizer N v)
    (a : H →L[ℂ] H) (ha : a ∈ N) (ha' : a ∈ C.commutant) : a ∈ C := by
  refine hmax a (hd a ha ?_) ha'
  intro t ht x hx
  rw [hx.2 a ha]
  by_cases h : t = 1
  · simp [h]
  rw [masa_eigen_orthogonal N v Q C hm hs hc hmax a ha ha' ht h hx,mul_zero]

end
end Entropy
