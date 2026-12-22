import Entropy.Matrix.Partition
import Entropy.Matrix.TensorShift
import Entropy.Matrix.Probability

namespace Entropy
open Finset
noncomputable section
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I]
  {M N : AlgebraData}
variable (α : (FreeGroup ι) →* (M ≃⋆ₐ[ℂ] M)) (τ : M → ℂ)

/-- The translates of the finite projection partition commute. -/
structure OrbitPartition {κ : Type} {B : AlgebraData} (γ : FreeGroup κ →* (B ≃⋆ₐ[ℂ] B))
    (I : Type) [Fintype I] [DecidableEq I] extends LabelPartition I B where
  compatible : ∀ g h : FreeGroup κ, ∀ i k, Commute (γ g (atom i)) (γ h (atom k))

variable (P : OrbitPartition α I)

def orbitSites : SiteUnits (FreeGroup ι) I M where
  unit g i _ := α g (P.atom i)
  comm g h _ i _ k _ := P.compatible g h i k

def orbitWord (A : Finset (FreeGroup ι)) (w : Config A I) := tensorWord (orbitSites α P) w w

def commutesOrbit (x : M) := ∀ g i, Commute x (α g (P.atom i))

/-- Maximal abelianness and generation in the trace 2-norm. -/
def generatesMASA : Prop :=
  (∀ x y, commutesOrbit α P x → commutesOrbit α P y → Commute x y) ∧
  ∀ x, commutesOrbit α P x → ∀ ε : ℝ, 0 < ε →
    ∃ (A : Finset (FreeGroup ι)) (c : Config A I → ℂ),
      let y := ∑ w, c w • orbitWord α P A w
      (τ (star (x - y) * (x - y))).re < ε

def orbitRate := f (ι := ι) (fun A => spectralSum (fun w => (τ (orbitWord α P A w)).re))

def abelianRates : Set EReal := {z | ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (Q : OrbitPartition α K), generatesMASA α τ Q ∧ orbitRate α τ Q = z}

def abelianInvariant := sSup (abelianRates α τ)

theorem empty_abelian_invariant (h : abelianRates α τ = ∅) :
    abelianInvariant α τ = ⊥ := by rw [abelianInvariant,h,sSup_empty]

variable (β : (FreeGroup ι) →* (N ≃⋆ₐ[ℂ] N)) (σ : N → ℂ) (θ : M ≃⋆ₐ[ℂ] N)
  (he : ∀ g x, β g (θ x) = θ (α g x)) (ht : ∀ x, σ (θ x) = τ x)

def moveOrbit (he : ∀ g x, β g (θ x) = θ (α g x)) : OrbitPartition β I where
  atom i := θ (P.atom i)
  total := by rw [← map_sum,P.total,map_one]
  ortho := by
    intro i k
    rw [← map_mul,P.ortho]
    split <;> simp
  adj := by intro i; rw [← map_star,P.adj]
  compatible := by
    intro g h i k
    rw [he,he]
    exact (P.compatible g h i k).map θ

include he in
omit [Fintype ι] in
theorem move_orbit_word (A : Finset (FreeGroup ι)) (w : Config A I) :
    orbitWord β (moveOrbit α P β θ he) A w = θ (orbitWord α P A w) := by
  unfold orbitWord tensorWord
  rw [Finset.map_noncommProd]
  apply noncommProd_congr rfl
  intro g hg
  rw [wordEntry,wordEntry,dif_pos hg,dif_pos hg]
  exact he _ _

include he ht in
theorem abelian_rates_subset : abelianRates α τ ⊆ abelianRates β σ := by
  rintro _ ⟨K,fk,dk,Q,⟨hc,hg⟩,rfl⟩
  let D := moveOrbit α Q β θ he
  have hh (x : M) (hx : commutesOrbit β D (θ x)) : commutesOrbit α Q x := by
    intro g i
    apply (show Function.Injective θ from θ.injective)
    rw [map_mul,map_mul,← he]
    exact (hx g i).eq
  refine ⟨K,fk,dk,D,⟨?_,?_⟩,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := (show Function.Surjective θ from θ.surjective) x
    obtain ⟨y,rfl⟩ := (show Function.Surjective θ from θ.surjective) y
    exact fun hx hy => (hc _ _ (hh _ hx) (hh _ hy)).map θ
  · intro x hx ε hε
    obtain ⟨x,rfl⟩ := (show Function.Surjective θ from θ.surjective) x
    obtain ⟨A,c,h⟩ := hg _ (hh _ hx) ε hε
    refine ⟨A,c,?_⟩
    dsimp only [D]
    have hw (w : Config A K) : c w • orbitWord (ι := ι) β (moveOrbit α Q β θ he) A w =
        θ (c w • orbitWord α Q A w) := by rw [move_orbit_word,map_smul]
    simp_rw [hw]
    rw [← map_sum,← map_sub,← map_star,← map_mul,ht]
    exact h
  · simp only [orbitRate,D,move_orbit_word α Q β θ he,ht]

include he ht in
theorem abelian_conjugacy : abelianInvariant α τ = abelianInvariant β σ := by
  unfold abelianInvariant
  congr 1
  apply Set.Subset.antisymm (abelian_rates_subset α τ β σ θ he ht)
  apply abelian_rates_subset β σ α τ θ.symm
  · intro g y
    apply (show Function.Injective θ from θ.injective)
    rw [← he,θ.apply_symm_apply,θ.apply_symm_apply]
  · intro y
    rw [← ht,θ.apply_symm_apply]

end
end Entropy
