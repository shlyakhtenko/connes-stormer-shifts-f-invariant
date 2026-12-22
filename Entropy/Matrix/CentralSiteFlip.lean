import Entropy.Matrix.ShiftCharts
import Entropy.Matrix.BlockFlip
namespace Entropy
open MeasureTheory Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Group G] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (S : TensorSystem G (infiniteMatrixAlgebra G I))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

def siteSwap (g h : G) : infiniteMatrixAlgebra G I :=
  ∑ i : I, ∑ j : I, S.site g (b (single i j 1)) * S.site h (b (single j i 1))

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem site_swap_image {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : (infiniteMatrixAlgebra G I).carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (g h : G) :
    let F := fun a => (π.comp (S.site a)).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b)
    π (siteSwap S b g h) = blockFlip (F g) (F h) := by
  intro F
  simp only [siteSwap,map_sum,map_mul]
  rfl

theorem site_swap_central (hν : ∀ i, 0 < ν.real {i})
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) (g h : G) :
    let p := matrixProductState ν G
    p.gnsStarAlgHom (siteSwap S b g h) ∈
      stateCentralizer (shiftClosure ν G) (cyclicVector p) := by
  intro p
  let π : (infiniteMatrixAlgebra G I).carrier →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  let F := fun a => (π.comp (S.site a)).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b)
  obtain ⟨_,_,j,_,hj,he⟩ := shift_word_charts ν G hν S b hb
  have e (x : G) (i k : I) : stateEigen (shiftClosure ν G) (cyclicVector p)
      (ν.real {i} / ν.real {k}) (siteUnit (F x) i k) := by
    let A : Finset G := {x}
    let a : I → Config A I := fun t _ => t
    have hw (l : I) : blockWeight (rootMass ν) (a l) ^ 2 = ν.real {l} := by
      simp [blockWeight,a,A,rootMass,Real.sq_sqrt measureReal_nonneg]
    have z := he A (a i) (a k)
    rw [div_pow,hw,hw,hj] at z
    simp only [A,tensorWord,Finset.noncommProd_singleton,wordEntry,
      dif_pos (Finset.mem_singleton_self x)] at z
    exact z
  rw [site_swap_image S b π]
  exact blockFlip_central (F g) (F h) _ _ _ (e g) (e h)
end
end Entropy
