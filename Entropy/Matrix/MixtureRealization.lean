import Entropy.Matrix.MixedVector
import Entropy.Matrix.MixtureChain

namespace Entropy
open Matrix VonNeumannAlgebra WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000
variable {H I κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype κ] (v : H) (w : κ → H) (r : ℝ)
local notation "E" => PiLp 2 (fun _ : Option κ => H)

variable [DecidableEq κ] [Fintype I] [DecidableEq I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (B : VonNeumannAlgebra H)
local notation "g" => StarAlgHom.comp (amplifyHom (H := H) (Option κ)) f

theorem mixed_inf_eq (hr : r ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (_ht : 0 ≤ t) :
    mixtureInf f v B w r t = siteInf g (mixedVector v w r) (amplifiedAlgebra (Option κ) B) t := by
  unfold mixtureInf siteInf
  congr 1
  ext c
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨amplify x,amplified_mem _ _ hx,mixed_cost v w r f hr t x⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := amplified_rep _ _ hy
  exact ⟨x,hx,(mixed_cost v w r f hr t x).symm⟩

theorem mixed_realization (hr : r ∈ Set.Icc (0:ℝ) 1) (hu : ‖mixedVector v w r‖ = 1) :
    RealizesMixture f v B w r :=
  ⟨E,inferInstance,inferInstance,inferInstance,g,mixedVector v w r,amplifiedAlgebra (Option κ) B,
    hu,mixed_inf_eq v w r f B hr⟩

theorem mixed_divergence_eq (hr : r ∈ Set.Icc (0:ℝ) 1) :
    mixtureDivergence f v B w r =
      siteDivergence g (mixedVector v w r) (amplifiedAlgebra (Option κ) B) := by
  unfold mixtureDivergence siteDivergence
  rw [mixture_kernel_eq f v B w g (mixedVector v w r) _ r (mixed_inf_eq v w r f B hr)]
end
end Entropy
