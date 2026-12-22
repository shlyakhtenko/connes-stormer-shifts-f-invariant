import Entropy.Matrix.StateModel
import Entropy.Matrix.FaithfulChoi
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ
local notation "p" => modularPair s.model

/-- Joint state in matrix-unit coordinates on the opposite local algebra.
The Gram vectors are the GNS vectors of a tensor a single column. -/
def HasJointGram {A : AlgebraData} {D : Type} (f : D → D → A → ℂ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (w : D → A.carrier →ₗ[ℂ] K), ∀ i j x y,
      f j i (star x * y) = ⟪w i x,w j y⟫_ℂ

def jointEntries (u : Channel (fullMatrix I) (vnData M)) (i j : I) (x : vnData M) :=
  (p).form x (u (Matrix.single i j 1))

theorem joint_entries_gram (u : Channel (fullMatrix I) (vnData M)) :
    HasJointGram (A := vnData M) (jointEntries s u) := by
  obtain ⟨b,hb⟩ := unit_gram u
  let w (i : I) : (vnData M).carrier →ₗ[ℂ] PiLp 2 (fun _ : I => s.ρ.GNS) :=
    { toFun := fun x => WithLp.toLp 2 (fun k => (p).vec x (b k i))
      map_add' := by
        intro x y
        ext k
        change s.model.act (x+y) ((modularActions s.model).right (star (b k i)) s.model.ξ) = s.model.act x ((modularActions s.model).right (star (b k i)) s.model.ξ) + s.model.act y ((modularActions s.model).right (star (b k i)) s.model.ξ)
        rw [map_add]; rfl
      map_smul' := by
        intro z x
        ext k
        change s.model.act (z • x) ((modularActions s.model).right (star (b k i)) s.model.ξ) = z • s.model.act x ((modularActions s.model).right (star (b k i)) s.model.ξ)
        rw [map_smul]; rfl }
  refine ⟨_,inferInstance,inferInstance,inferInstance,w,?_⟩
  intro i j x y
  rw [jointEntries,hb,map_sum,PiLp.inner_apply]
  exact sum_congr rfl fun k _ => (p).gram_eq x y (b k i) (b k j)

omit [Nonempty I] in
theorem joint_entries_marginal (u : Channel (fullMatrix I) (vnData M)) (x : vnData M) :
    ∑ i, jointEntries s u i i x = s.ρ x := by
  simp only [jointEntries,← map_sum,Matrix.sum_single_one]
  rw [u.unital,modular_formula,star_one,s.model.one,s.model.fixed,s.model_act,s.model_vector]
  have h := s.vector_eq x
  rw [s.equiv_apply] at h
  exact h
end
end Entropy
