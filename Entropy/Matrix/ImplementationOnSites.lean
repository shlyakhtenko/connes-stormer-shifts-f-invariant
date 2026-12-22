import Entropy.Matrix.CentralizerShift
import Entropy.Matrix.TensorExtension
import Entropy.Matrix.ProductReiter
namespace Entropy
open MeasureTheory Filter Matrix VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Group G] [DecidableEq G]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
  (S : TensorSystem G (infiniteMatrixAlgebra G I))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)


theorem implementation_on_sites
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x)
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (h : implementsProductShift ν G U) (g : G) (a : infiniteMatrixAlgebra G I) :
    (U g).conjStarAlgEquiv ((matrixProductState ν G).gnsStarAlgHom a) =
      (matrixProductState ν G).gnsStarAlgHom (S.shift g a) := by
  let β := innerAction (T := waveAlgebra (G → I)) waveSite (waveAction G I) wave_covariant
  have he : S.shift g a = β g a := by
    refine tensor_equivariant (M := infiniteMatrixAlgebra G I) S (StarAlgHom.id ℂ _) β ?_ g a
    intro d i x
    obtain ⟨y,rfl⟩ := b.surjective x
    apply Subtype.ext
    change (S.site (d*i) (b y) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveAction G I d (S.site i (b y) : siteClosure (T := waveAlgebra (G → I)) waveSite).val
    rw [hb,hb,wave_covariant]
  rw [he]
  exact h.2.1 g a
end
end Entropy
