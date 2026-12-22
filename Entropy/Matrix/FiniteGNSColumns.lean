import Entropy.Matrix.RelativeOffset
import Entropy.Matrix.FiniteOrbit

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "Ω" => cyclicVector (M := vnData B) ψ
local notation "E" => PiLp 2 (fun _ : ι => H)
variable (w : ι → H)

theorem finite_gns_columns
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ) :
    ∃ T : ψ.GNS →L[ℂ] E, (∀ y, ‖T y‖ = ‖y‖) ∧
      ∀ (a : vnData B) i, T (ψ.gnsStarAlgHom a Ω) i = a.val (w i) := by
  let e : vnData B →ₗ[ℂ] ψ.GNS := {
    toFun a := ψ.gnsStarAlgHom a Ω
    map_add' := fun a b => by rw [map_add]; rfl
    map_smul' := fun r a => by rw [map_smul]; rfl }
  let f := orbitMap (M := vnData B) B.toStarSubalgebra.subtype (toLp 2 w)
  have hn (a : vnData B) : ‖f a‖ = ‖e a‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (⟪amplify a.val (toLp 2 w),amplify a.val (toLp 2 w)⟫_ℂ).re =
      (⟪ψ.gnsStarAlgHom a Ω,ψ.gnsStarAlgHom a Ω⟫_ℂ).re
    rw [cyclic_pair, hw, amplify_inner, PiLp.inner_apply]
    rfl
  let T := f.extendOfNorm e
  have he (a : vnData B) : T (ψ.gnsStarAlgHom a Ω) = f a :=
    LinearMap.extendOfNorm_eq (f := f) (e := e) (cyclic_dense (M := vnData B) ψ)
      ⟨1,fun b => by rw [hn,one_mul]⟩ a
  exact ⟨T,fun y => (cyclic_dense (M := vnData B) ψ).induction_on
    (p := fun z => ‖T z‖ = ‖z‖) y (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a => (congrArg norm (he a)).trans (hn a)),
    fun a i => congrArg (fun u : E => u i) (he a)⟩
end
end Entropy
