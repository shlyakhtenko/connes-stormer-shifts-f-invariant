import Entropy.Matrix.OrbitInfimum

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (v : H)

variable {A N : VonNeumannAlgebra H} (ha : A ≤ M) (hn : N ≤ M) (h : A ≤ N.commutant)
    (he : ∀ x ∈ A, Commute (orbitSupport M v) x)

include ha he in
theorem orbit_matrix_factor (hf : matrixFactor A) : matrixFactor (orbitAlgebra M v A) := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hf
  have hf' (X) := (hf (f X)).mpr ⟨X,rfl⟩
  exact ⟨I,fi,di,ni,_,orbit_factor M v f hf (fun X => ha (hf' X)) (fun X => he _ (hf' X))⟩

include ha hn h he in
theorem orbit_join_factor (hf : matrixFactor A) :
    orbitAlgebra M v (A ⊔ N) = orbitAlgebra M v A ⊔ orbitAlgebra M v N := by
  obtain ⟨I,fi,di,ni,f,hf⟩ := hf
  exact orbit_join M v ha hn h he f hf

theorem orbit_nontrivial (hv : ‖v‖ = 1) : Nontrivial (commonOrbit M v) := by
  refine ⟨orbitPoint M v,0,?_⟩
  intro he
  have hn : ‖orbitPoint M v‖ = 1 := hv
  simp [he] at hn

include ha hn h he in
theorem orbit_factor_entropy [Nontrivial H] (hf : matrixFactor A) (hv : ‖v‖ = 1)
    (hp : orbitSupport M v ∈ N) :
    factorEntropy (orbitPoint M v) (orbitAlgebra M v A) (orbitAlgebra M v N) =
      factorEntropy v A N := by
  letI := orbit_nontrivial M v hv
  have hu : ‖orbitPoint M v‖ = 1 := hv
  have hh := orbit_join_factor M v ha hn h he hf
  obtain ⟨I,fi,di,ni,f,hf⟩ := hf
  have hf' (X) := (hf (f X)).mpr ⟨X,rfl⟩
  have h₁ := fun X => ha (hf' X)
  have h₂ := fun X => he _ (hf' X)
  rw [factor_entropy_eq _ (orbit_factor M v f hf h₁ h₂) _ hu
    (orbit_algebra_commutant M v ha hn h he),factor_entropy_eq f hf v hv h]
  unfold traceConditional
  rw [← hh,orbit_divergence M v f h₁ h₂ (sup_le ha hn) ((show N ≤ A ⊔ N from le_sup_right) hp)]
end
end Entropy
