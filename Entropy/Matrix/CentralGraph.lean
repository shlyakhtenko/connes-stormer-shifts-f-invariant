import Entropy.Matrix.CornerPhase
import Entropy.Matrix.EigenCross

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

def centralGraph (a : H →L[ℂ] H) (b : K →L[ℂ] K) : Prop :=
  ∃ c : M.toStarSubalgebra, a = c.val ∧ b = (θ c).val

variable {M N θ} {a c : H →L[ℂ] H} {b d : K →L[ℂ] K}

theorem centralGraph.mul (ha : centralGraph M N θ a b) (hc : centralGraph M N θ c d) :
    centralGraph M N θ (a*c) (b*d) := by
  obtain ⟨u,rfl,rfl⟩ := ha
  obtain ⟨v,rfl,rfl⟩ := hc
  exact ⟨u*v,rfl,by rw [map_mul]; rfl⟩

theorem centralGraph.add (ha : centralGraph M N θ a b) (hc : centralGraph M N θ c d) :
    centralGraph M N θ (a+c) (b+d) := by
  obtain ⟨u,rfl,rfl⟩ := ha
  obtain ⟨v,rfl,rfl⟩ := hc
  exact ⟨u+v,rfl,by rw [map_add]; rfl⟩

theorem centralGraph.adjoint (ha : centralGraph M N θ a b) :
    centralGraph M N θ (star a) (star b) := by
  obtain ⟨u,rfl,rfl⟩ := ha
  exact ⟨star u,rfl,by rw [map_star]; rfl⟩

theorem centralGraph.sum {I : Type} (s : Finset I)
    (u : I → H →L[ℂ] H) (v : I → K →L[ℂ] K)
    (h : ∀ i ∈ s, centralGraph M N θ (u i) (v i)) :
    centralGraph M N θ (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end
end Entropy
