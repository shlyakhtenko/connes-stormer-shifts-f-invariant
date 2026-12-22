import Entropy.Matrix.SumBernoulli
import Entropy.Matrix.BlockValue

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
attribute [local instance] vpGroup vpSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (d : κ → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  (p : κ → ℝ) (D : ∀ a, Density (d a)) (ι : Type) [DecidableEq ι] [Fintype ι]

def SumShiftValues : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (V : VonNeumannAlgebra H) (m : ModularModel (vnData V) H)
    (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
    let n := restrictModular (A := vnData (vnCenter V)) (centerEmbedding V) m
    let h := spectralSum p + ∑ a, p a * vonEntropy (D a)
    SumBernoulli d p D V α m.ξ ∧ EigenDetermines m ∧
    (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) ∧
    (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
    actionValue (modularPair m) (concretePredual V) α =
      some ((2 * h - spectralSum p : ℝ) : EReal) ∧
    actionValue (modularPair n) (concretePredual (vnCenter V)) (centerAction V α) =
      some (spectralSum p : EReal) ∧
    normalizedActionValue (modularPair m) (concretePredual V) α
      (modularPair n) (concretePredual (vnCenter V)) (centerAction V α)
      (concreteCenterRestriction V α m) = some (h : EReal)

theorem sum_values_of_block {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
    (l : I → κ) (hl : ∀ a, (∑ i, if l i = a then ν.real {i} else 0) = p a)
    (hs : spectralSum (fun i => ν.real {i}) = spectralSum p + ∑ a, p a * vonEntropy (D a))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : VonNeumannAlgebra H) (m : ModularModel (vnData V) H)
    (α : FreeGroup ι →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (hb : SumBernoulli d p D V α m.ξ)
    (ha : ∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x)
    (hi : ∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b)
    (heig : EigenDetermines m)
    (hv : BlockShiftValues ν l V m α) : SumShiftValues d p D ι := by
  refine ⟨H,inferInstance,inferInstance,inferInstance,V,m,α,hb,heig,ha,hi,?_⟩
  unfold BlockShiftValues HasLabelValue at hv
  dsimp only at hv
  rw [show (fun a => ∑ i, if l i = a then ν.real {i} else 0) = p from funext hl,hs] at hv
  exact hv

theorem direct_sum_shift_normalized
    (hp : ∀ a, 0 < p a) (ht : ∑ a, p a = 1) (hd : ∀ a, (D a).matrix.PosDef) :
    SumShiftValues d p D ι := by
  letI : MeasurableSpace (Σ a, d a) := ⊤
  letI : MeasurableSingletonClass (Σ a, d a) := ⟨fun _ => trivial⟩
  obtain ⟨ν,hprob,hν,hq,hl,hs⟩ := sum_site_law d p D hp ht hd
  letI : IsProbabilityMeasure ν := hprob
  letI : Nonempty (Σ a, d a) := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  have H := block_shift_normalized ν Sigma.fst ι hν
  unfold BlockShiftStatement at H
  dsimp only at H
  obtain ⟨S,b,P,hb,hP,h⟩ := H
  let f := matrixProductState ν (FreeGroup ι)
  let V := pinchedClosure (T := infiniteMatrixAlgebra (FreeGroup ι) (Σ a, d a)) f.gnsStarAlgHom P
  obtain ⟨φ,α,m,hφ,hg,hξ,ha,hi,heig,hval⟩ := h
  have h1 : f 1 = 1 := productFunctional_one ν (FreeGroup ι)
  letI : Nontrivial (infiniteMatrixAlgebra (FreeGroup ι) (Σ a, d a)).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg f h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  refine sum_values_of_block d p D ι ν Sigma.fst hl hs V m α ?_ ha hi heig hval
  · rw [hξ]
    refine sum_bernoulli_model d p D S b f.gnsStarAlgHom P hP (cyclicVector f)
      (productFunctional ν (FreeGroup ι)) ?_ h1 ?_ φ α hφ hg.2.1
    · intro a
      simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair f 1 a
    · intro A i k
      refine (site_word_state ν S b hb A i k).trans ?_
      simp only [hq]

end
end Entropy
