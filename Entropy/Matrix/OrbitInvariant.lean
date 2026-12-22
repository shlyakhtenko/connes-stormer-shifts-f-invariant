import Entropy.Matrix.OrbitMaximal

namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I] {M : AlgebraData}
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)


theorem orbit_generated (B : VonNeumannAlgebra H) :
    leftOrbit ρ α P ≤ B ↔ ∀ g i, ρ (α g (P.atom i)) ∈ B := by
  refine ⟨fun h g i => h (left_atom_mem ρ α P g i),?_⟩
  intro h
  apply sSup_le
  rintro _ ⟨A,rfl⟩
  apply partition_le
  intro w
  change ρ (orbitWord α P A w) ∈ B
  unfold orbitWord tensorWord
  apply Finset.noncommProd_induction A _ _ (fun x => ρ x ∈ B)
  · intro x y hx hy
    rw [map_mul]
    exact B.mul_mem hx hy
  · rw [map_one]; exact B.one_mem
  · intro g hg
    rw [wordEntry,dif_pos hg]
    exact h _ _

/-- Maximality and invariance in the represented ambient algebra. -/
def invariantOrbitMASA (B : VonNeumannAlgebra H) :=
  leftOrbit ρ α P ≤ B ∧ leftOrbit ρ α P ≤ (leftOrbit ρ α P).commutant ∧
  (∀ x ∈ B, x ∈ (leftOrbit ρ α P).commutant → x ∈ leftOrbit ρ α P) ∧
  ∀ g x, ρ (α g x) ∈ leftOrbit ρ α P ↔ ρ x ∈ leftOrbit ρ α P

theorem invariant_of_maximal (B : VonNeumannAlgebra H) (hr : ∀ a, ρ a ∈ B)
    (hi : Function.Injective ρ)
    (hm : ∀ x ∈ B, x ∈ (leftOrbit ρ α P).commutant → x ∈ leftOrbit ρ α P) :
    invariantOrbitMASA ρ α P B := by
  have h (g : FreeGroup ι) (x : M) (hx : ρ x ∈ leftOrbit ρ α P) :
      ρ (α g x) ∈ leftOrbit ρ α P := by
    apply hm _ (hr _)
    apply orbit_commutant
    intro k i
    have hc : Commute x (α (g⁻¹*k) (P.atom i)) := by
      apply hi
      rw [map_mul ρ,map_mul ρ]
      exact (mem_commutant_iff.mp (orbit_abelian ρ α P hx) _ (left_atom_mem ρ α P (g⁻¹*k) i)).symm
    have e : α g (α (g⁻¹*k) (P.atom i)) = α k (P.atom i) := by
      have hh := congrArg (fun f : M ≃⋆ₐ[ℂ] M => f (P.atom i)) (map_mul α g (g⁻¹*k))
      rw [mul_inv_cancel_left] at hh
      exact hh.symm
    exact e ▸ hc.map (α g)
  refine ⟨(orbit_generated ρ α P B).mpr (fun _ _ => hr _),orbit_abelian ρ α P,hm,?_⟩
  intro g x
  refine ⟨fun hx => ?_,h g x⟩
  have e : α g⁻¹ (α g x) = x := by
    rw [← show α (g⁻¹*g) x = α g⁻¹ (α g x) by rw [map_mul];rfl,inv_mul_cancel,map_one]
    rfl
  exact e ▸ h g⁻¹ (α g x) hx

end
end Entropy
