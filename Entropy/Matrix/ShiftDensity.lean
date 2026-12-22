import Entropy.Matrix.ShiftModular
import Entropy.Matrix.OneSite

namespace Entropy
open MeasureTheory Matrix Finset
open scoped ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

def siteAmplitude (i : I) : ℂ := rootMass ν i

omit [Fintype I] [Nonempty I] [MeasurableSingletonClass I] [IsProbabilityMeasure ν] in
theorem amplitude_star : (diagonal (siteAmplitude ν))ᴴ = diagonal (siteAmplitude ν) := by
  simp [diagonal_conjTranspose,siteAmplitude]

omit [Nonempty I] in
theorem amplitude_trace :
    ((diagonal (siteAmplitude ν))ᴴ * diagonal (siteAmplitude ν)).trace = 1 := by
  rw [amplitude_star,diagonal_mul_diagonal,trace]
  simp [siteAmplitude,rootMass,← sq,← Complex.ofReal_pow,Real.sq_sqrt measureReal_nonneg,
    ← Complex.ofReal_sum]

def siteJoint : Density (I × I) :=
  jointDensity (modularPair (hsModel (diagonal (siteAmplitude ν)) (amplitude_star ν)
    (amplitude_trace ν))) (matrixIdentity I) (matrixIdentity I)

theorem siteJoint_pure : vonEntropy (siteJoint ν) = 0 :=
  full_site_pure _ (amplitude_star ν) (amplitude_trace ν)

theorem siteJoint_entry (i r k l : I) :
    (siteJoint ν).matrix (i,r) (k,l) =
      if i = r ∧ k = l then (rootMass ν i : ℂ) * rootMass ν k else 0 := by
  exact (hs_units _ (amplitude_star ν) (amplitude_trace ν) i r k l).trans
    (by simp [siteAmplitude])

theorem siteJoint_power {G : Type} {A : Finset G} (i r k l : Config A I) :
    (∏ g : A, (siteJoint ν).matrix (i g,r g) (k g,l g)) =
      if i = r ∧ k = l then
        (blockWeight (rootMass ν) i : ℂ) * blockWeight (rootMass ν) k else 0 := by
  simp_rw [siteJoint_entry]
  by_cases h : i = r ∧ k = l
  · obtain ⟨rfl,rfl⟩ := h
    simp [blockWeight,prod_mul_distrib]
  · rw [if_neg h]
    have he : ∃ g, ¬(i g = r g ∧ k g = l g) := by
      by_contra! hc
      exact h ⟨funext fun g => (hc g).1,funext fun g => (hc g).2⟩
    obtain ⟨g,hg⟩ := he
    exact prod_eq_zero (mem_univ g) (if_neg hg)

theorem siteJoint_marginal :
    vonEntropy (marginalA (siteJoint ν)) = spectralSum (fun i => ν.real {i}) := by
  let r := fun _ : I => ()
  have hp : ∀ x, matrixIdentity I x = pinch r x := by
    intro x
    change x = pinch r x
    ext i j
    simp [pinch_entry,r]
  have he := (hs_entropies r _ (amplitude_star ν) (amplitude_trace ν) (matrixIdentity I) hp).2
  have hw : (fun i => Complex.normSq (siteAmplitude ν i)) = (fun i => ν.real {i}) := by
    funext i
    simp [siteAmplitude,rootMass,Complex.normSq_ofReal,← sq,Real.sq_sqrt measureReal_nonneg]
  rw [hw] at he
  exact he

theorem shift_joint_power {G : Type} [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i})
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveSite g x)
    (u : ChannelFamily (vnData (shiftClosure ν G)) (fun A : Finset G => Config A I))
    (hu : ∀ A i k, u.ch A (single i k 1) =
      shiftInclusion ν G (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) :
    let p := matrixProductState ν G
    ∃ m : ModularModel (vnData (shiftClosure ν G)) p.GNS,
      m.ξ = cyclicVector p ∧
      (∀ (a : (shiftClosure ν G).toStarSubalgebra) x, m.act a x = a.val x) ∧
      (∀ (g : G) (U : p.GNS ≃ₗᵢ[ℂ] p.GNS), U (cyclicVector p) = cyclicVector p →
        (∀ a, U.conjStarAlgEquiv (p.gnsStarAlgHom a) = p.gnsStarAlgHom (S.shift g a)) →
        ∀ x, U (m.J x) = m.J (U x)) ∧
      (∀ A (i k : Config A I), ∃ c : ℝ, 0 < c ∧
        let x := p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)
        m.J (star x m.ξ) = (c : ℂ) • x m.ξ) ∧
      ∀ A x y, (jointDensity (modularPair m) (u.ch A) (u.ch A)).matrix x y =
        ∏ g : A, (siteJoint ν).matrix (x.1 g,x.2 g) (y.1 g,y.2 g) := by
  intro p
  obtain ⟨m,hξ,ha,hj,heig,he⟩ := matrix_shift_modular ν hν S b hb
  refine ⟨m,hξ,ha,hj,heig,?_⟩
  rintro A ⟨i,r⟩ ⟨k,l⟩
  change (modularPair m).form (u.ch A (single k i 1)) (u.ch A (single r l 1)) = _
  rw [hu,hu,he]
  exact (siteJoint_power ν i r k l).symm

end
end Entropy
