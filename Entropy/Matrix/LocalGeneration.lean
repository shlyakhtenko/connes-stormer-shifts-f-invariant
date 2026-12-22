import Entropy.Matrix.TensorExtension
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Entropy.Matrix.GeneratingLimit

namespace Entropy
open Filter
open scoped InnerProductSpace
variable {G : Type} [Group G] {T M : AlgebraData}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (S : TensorSystem G T)
  (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M)
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)

def DeterminesNormal : Prop :=
  ∀ u v : X, (∀ U (b : S.block U), e.symm (φ (S.incl U b)) u = e.symm (φ (S.incl U b)) v) →
    ∀ a : M, e.symm a u = e.symm a v

theorem local_normal_generation
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hi : Function.Injective ρ)
    (hn : ∀ u v : H, ∃ w : X, ∀ a : M, ⟪u,ρ a v⟫_ℂ = e.symm a w)
    (hd : DenseRange (fun x => π x ξ))
    (E : ∀ U, Channel M (S.block U).toAlgebraData)
    (hfix : ∀ U (a : M) (b c : S.block U),
      ⟪π (S.incl U b) ξ,ρ (φ (S.incl U (E U a))) (π (S.incl U c) ξ)⟫_ℂ =
      ⟪π (S.incl U b) ξ,ρ a (π (S.incl U c) ξ)⟫_ℂ) :
    Generating e S α φ ∧ DeterminesNormal e S φ := by
  let Q := fun A => (restrictChannel S φ A).comp (E A)
  suffices hdense : Dense (fixedTests e Q : Set X) by
    have ht := average_tendsto e Q hdense
    refine ⟨generating_of_approximation e S α φ he E ht,?_⟩
    intro u v h a
    exact tendsto_nhds_unique ((ht a u).congr (fun U => h U (E U a))) (ht a v)
  apply fixedTests_dense
  intro a ha
  have hlocal (U : Finset G) (b c : S.block U) :
      ⟪π (S.incl U b) ξ,ρ a (π (S.incl U c) ξ)⟫_ℂ = 0 := by
    obtain ⟨w,hw⟩ := hn (π (S.incl U b) ξ) (π (S.incl U c) ξ)
    rw [hw]
    apply ha
    change ∀ᶠ V in (atTop : Filter (Finset G)), ∀ d : M,
      e.symm (φ (S.incl V (E V d))) w = e.symm d w
    filter_upwards [eventually_ge_atTop U] with V huv
    intro d
    rw [← hw,← hw]
    simpa only [includeBlock_apply] using
      hfix V d (includeBlock S huv b) (includeBlock S huv c)
  have hv : ∀ u v : H, ⟪u,ρ a v⟫_ℂ = 0 := by
    refine hd.induction_on₂ (p := fun u v => ⟪u,ρ a v⟫_ℂ = 0)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    have hπ : Continuous π := by fun_prop
    have ht : Dense (localElements S) := S.dense
    refine ht.denseRange_val.induction_on₂
      (p := fun b c => ⟪π b ξ,ρ a (π c ξ)⟫_ℂ = 0)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    obtain ⟨U,b,c,hb,hc⟩ := local_pair S x y
    rw [← hb,← hc]
    exact hlocal U b c
  apply hi
  rw [map_zero]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [hv,ContinuousLinearMap.zero_apply,inner_zero_right]

theorem generating_of_local_coefficients
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hi : Function.Injective ρ)
    (hn : ∀ u v : H, ∃ w : X, ∀ a : M, ⟪u,ρ a v⟫_ℂ = e.symm a w)
    (hd : DenseRange (fun x => π x ξ))
    (E : ∀ U, Channel M (S.block U).toAlgebraData)
    (hfix : ∀ U (a : M) (b c : S.block U),
      ⟪π (S.incl U b) ξ,ρ (φ (S.incl U (E U a))) (π (S.incl U c) ξ)⟫_ℂ =
      ⟪π (S.incl U b) ξ,ρ a (π (S.incl U c) ξ)⟫_ℂ) :
    Generating e S α φ := by
  exact (local_normal_generation e S α φ π ρ ξ he hi hn hd E hfix).1

end Entropy
