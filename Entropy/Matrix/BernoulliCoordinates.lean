import Entropy.Matrix.FaithfulSum

namespace Entropy
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 650000
variable {A B : AlgebraData} (ρ : A →ₚ[ℂ] ℂ)
  {G : Type} [Group G] [DecidableEq G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def BernoulliModel (V : VonNeumannAlgebra H) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (ξ : H) : Prop :=
  ∃ j : G → (A →⋆ₐ[ℂ] (H →L[ℂ] H)),
    (∀ g, Function.Injective (j g)) ∧
    (∀ a, a ∈ V.commutant ↔ ∀ g X, Commute (j g X) a) ∧
    (∀ g X, ∃ y : V.toStarSubalgebra, y.val = j g X ∧
      ∀ h, (α h y : V.toStarSubalgebra).val = j (h * g) X) ∧
    ∃ hc : ∀ g h, g ≠ h → ∀ X Y, Commute (j g X) (j h Y),
      ∀ (U : Finset G) (X : G → A),
        ⟪ξ,(U.noncommProd (fun g => j g (X g)) (fun i _ k _ hik => hc i k hik _ _)) ξ⟫_ℂ =
          ∏ g ∈ U, ρ (X g)

def pullState (e : B ≃⋆ₐ[ℂ] A) : B →ₚ[ℂ] ℂ where
  toLinearMap := ρ.toLinearMap.comp (StarAlgHomClass.toStarAlgHom (R := ℂ) e).toLinearMap
  monotone' := by
    intro x z hx
    change ρ (e x) ≤ ρ (e z)
    rw [← sub_nonneg,← map_sub,← map_sub]
    apply ρ.map_nonneg
    obtain ⟨y,hy⟩ := star_factor (sub_nonneg.mpr hx)
    rw [hy]
    rw [map_mul,map_star]
    exact star_mul_self_nonneg _

theorem pull_state_faithful (e : B ≃⋆ₐ[ℂ] A)
    (hf : ∀ x, 0 < x → 0 < ρ x) (x : B) (hx : 0 < x) :
    0 < pullState (A := A) (B := B) ρ e x := by
  apply hf (e x)
  refine lt_of_le_of_ne ?_ (fun h => hx.ne (e.injective ((map_zero e).trans h)))
  obtain ⟨y,rfl⟩ := star_factor hx.le
  rw [map_mul,map_star]
  exact star_mul_self_nonneg _

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (d : κ → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  (p : κ → ℝ) (D : ∀ a, Density (d a))

omit [DecidableEq G] [DecidableEq κ] in
theorem bernoulli_coordinates (V : VonNeumannAlgebra H)
    (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V)) (ξ : H)
    (e : (sumAlgebra d).carrier ≃⋆ₐ[ℂ] A) (he : ∀ X, ρ (e X) = sumState d p D X)
    (hb : SumBernoulli d p D V α ξ) : BernoulliModel (A := A) ρ V α ξ := by
  obtain ⟨j,hj,hc,ha,hm,hω⟩ := hb
  let k := fun g => (j g).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) e.symm)
  refine ⟨k,fun g => (hj g).comp e.symm.injective,?_,fun g X => ha g (e.symm X),
    fun g h hne X Y => hm g h hne _ _,?_⟩
  · intro a
    rw [hc]
    refine ⟨fun h g X => h g _,fun h g X => ?_⟩
    obtain ⟨Y,rfl⟩ := e.symm.surjective X
    exact h g Y
  · intro U X
    refine (hω U (fun g => e.symm (X g))).trans ?_
    apply prod_congr rfl
    intro g _
    rw [← he,e.apply_symm_apply]

attribute [local instance] vpGroup vpSpace
variable (ι : Type) [DecidableEq ι] [Fintype ι]

def BernoulliValues (h c : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (V : VonNeumannAlgebra H) (m : ModularModel (vnData V) H)
    (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
    let n := restrictModular (A := vnData (vnCenter V)) (centerEmbedding V) m
    BernoulliModel (A := A) ρ V α m.ξ ∧ EigenDetermines m ∧
    (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) ∧
    (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
    actionValue (modularPair m) (concretePredual V) α =
      some ((2 * h - c : ℝ) : EReal) ∧
    actionValue (modularPair n) (concretePredual (vnCenter V)) (centerAction V α) =
      some (c : EReal) ∧
    normalizedActionValue (modularPair m) (concretePredual V) α
      (modularPair n) (concretePredual (vnCenter V)) (centerAction V α)
      (concreteCenterRestriction V α m) = some (h : EReal)

theorem presented_bernoulli [∀ a, Nonempty (d a)]
    (e : (sumAlgebra d).carrier ≃⋆ₐ[ℂ] A)
    (h1 : ρ 1 = 1) (hf : ∀ x, 0 < x → 0 < ρ x) :
    ∃ (w : κ → ℝ) (F : ∀ a, Density (d a)),
      (∀ a, 0 < w a) ∧ (∑ a, w a = 1) ∧ (∀ a, (F a).matrix.PosDef) ∧
      (∀ X, ρ (e X) = sumState d w F X) ∧
      BernoulliValues (A := A) ρ ι (spectralSum w + ∑ a, w a * vonEntropy (F a))
        (spectralSum w) := by
  let φ := pullState (A := A) (B := sumAlgebra d) ρ e
  have hu : φ 1 = 1 := by
    change ρ (e 1) = 1
    rw [map_one,h1]
  obtain ⟨w,F,hw,ht,hd,he,hv⟩ := faithful_sum_shift d φ hu
    (pull_state_faithful (A := A) (B := sumAlgebra d) ρ e hf) ι
  obtain ⟨L,g,i,c,V,m,α,hb,heig,ha,hi,hvals⟩ := hv
  exact ⟨w,F,hw,ht,hd,he,L,g,i,c,V,m,α,
    bernoulli_coordinates (A := A) ρ d w F V α m.ξ e he hb,heig,ha,hi,hvals⟩

end
end Entropy
