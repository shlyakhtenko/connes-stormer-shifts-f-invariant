import Entropy.Matrix.OrbitComplement

namespace Entropy
open Matrix Finset
noncomputable section
variable {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  {M : AlgebraData} (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)

variable {B : AlgebraData} (β : FreeGroup ι →* (B ≃⋆ₐ[ℂ] B))
  (e : M →⋆ₐ[ℂ] B) (he : ∀ g a, β g (e a) = e (α g a))

def liftOrbit (he : ∀ g a, β g (e a) = e (α g a)) : OrbitPartition β I where
  atom i := e (P.atom i)
  total := by rw [← map_sum,P.total,map_one]
  ortho := by
    intro i k
    rw [← map_mul,P.ortho]
    split <;> simp
  adj := by intro i; rw [← map_star,P.adj]
  compatible := by
    intro g h i k
    rw [he,he]
    exact (P.compatible g h i k).map e

include he in
theorem lift_orbit_word (A : Finset (FreeGroup ι)) (w : Config A I) :
    orbitWord β (liftOrbit α P β e he) A w = e (orbitWord α P A w) := by
  unfold orbitWord tensorWord
  rw [Finset.map_noncommProd]
  apply noncommProd_congr rfl
  intro g hg
  rw [wordEntry,wordEntry,dif_pos hg,dif_pos hg]
  exact he _ _

include he in
theorem lift_orbit_rate [Fintype ι] (τ : M → ℂ) (σ : B → ℂ) (hs : ∀ a, σ (e a) = τ a) :
    orbitRate β σ (liftOrbit α P β e he) = orbitRate α τ P := by
  simp only [orbitRate,lift_orbit_word,hs]

omit [DecidableEq ι] in
include P in
theorem partition_nonempty [Nontrivial M] : Nonempty I := by
  by_contra! h
  have ht := P.total
  simp at ht

end
end Entropy
