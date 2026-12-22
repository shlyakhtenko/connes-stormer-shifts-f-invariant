import Entropy.Matrix.NormalAction

namespace Entropy
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P : Channel T T)

def pinchedCommutant : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range fun x => π (P x))
  centralizer_centralizer' := by simp

def pinchedClosure := (pinchedCommutant π P).commutant

theorem pinched_commutant_iff (a : H →L[ℂ] H) :
    a ∈ pinchedCommutant π P ↔ ∀ x, π (P x) * a = a * π (P x) := by
  change a ∈ StarSubalgebra.centralizer ℂ (Set.range fun x => π (P x)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h x
    exact (h _ ⟨x,rfl⟩).1
  · rintro h _ ⟨x,rfl⟩
    exact ⟨h x,by simpa only [map_star] using h (star x)⟩

theorem pinched_contains (x : T) : π (P x) ∈ pinchedClosure π P := by
  rw [pinchedClosure,VonNeumannAlgebra.mem_commutant_iff]
  exact fun a ha => ((pinched_commutant_iff π P a).mp ha x).symm

theorem pinched_le (a : H →L[ℂ] H) (ha : a ∈ pinchedClosure π P) :
    a ∈ normalClosure π := by
  rw [pinchedClosure,VonNeumannAlgebra.mem_commutant_iff] at ha
  rw [normalClosure,VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  exact ha y ((pinched_commutant_iff π P y).mpr fun x =>
    (commutant_iff π y).mp hy (P x))

theorem pinched_stable (θ : T ≃⋆ₐ[ℂ] T) (U : H ≃ₗᵢ[ℂ] H)
    (hu : ∀ x, U.conjStarAlgEquiv (π x) = π (θ x)) (hp : ∀ x, P (θ x) = θ (P x))
    (a : H →L[ℂ] H) (ha : a ∈ pinchedClosure π P) :
    U.conjStarAlgEquiv a ∈ pinchedClosure π P := by
  rw [pinchedClosure,VonNeumannAlgebra.mem_commutant_iff] at ha ⊢
  intro b hb
  have h : U.conjStarAlgEquiv.symm b ∈ pinchedCommutant π P := by
    rw [pinched_commutant_iff]
    intro x
    have hinj : Function.Injective U.conjStarAlgEquiv := U.conjStarAlgEquiv.injective
    apply hinj
    rw [map_mul,map_mul,hu,← hp,StarAlgEquiv.apply_symm_apply]
    exact (pinched_commutant_iff π P b).mp hb (θ x)
  simpa only [map_mul,StarAlgEquiv.apply_symm_apply] using
    congrArg U.conjStarAlgEquiv (ha _ h)

end
end Entropy
