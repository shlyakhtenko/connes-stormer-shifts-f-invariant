import Entropy.Matrix.SpectralConjugacy
import Entropy.Matrix.TomitaCore
import Entropy.Channel.Conjugacy

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] vpGroup vpSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  (m : ModularModel (vnData M) H) (n : ModularModel (vnData N) K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (α : FreeGroup ι →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))

theorem spectral_core_range
    (ha : ∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x)
    (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H)) :
    tomitaCoreRange m := by
  intro c hc
  let f : M.toStarSubalgebra →ₗ[ℂ] H :=
    (c : ℂ) • m.act.flip m.ξ + (modularRight m).flip m.ξ
  have hf (x : M.toStarSubalgebra) :
      f x = (c : ℂ) • x.val m.ξ + m.J (star x.val m.ξ) := by
    change (c : ℂ) • m.act x m.ξ + m.J (m.act (star x) (m.J m.ξ)) = _
    rw [m.fixed]
    erw [ha,ha]
    rfl
  have h : Submodule.span ℂ (spectralVectors m) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,hem,d,hdp,hj,rfl⟩
    let a : M.toStarSubalgebra := ⟨e,hem⟩
    have hcd : (c : ℂ) + d ≠ 0 := by exact_mod_cast (add_pos hc hdp).ne'
    refine ⟨((c : ℂ) + d)⁻¹ • a,?_⟩
    rw [map_smul,hf]
    change ((c : ℂ) + d)⁻¹ • ((c : ℂ) • e m.ξ + m.J (star e m.ξ)) = _
    rw [hj,← add_smul,inv_smul_smul₀ hcd]
  rw [← funext hf]
  exact Dense.mono (show (Submodule.span ℂ (spectralVectors m) : Set H) ⊆ Set.range f from h) hd

theorem core_conjugacy
    (ha : ∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x)
    (hb : ∀ (b : N.toStarSubalgebra) y, n.act b y = b.val y)
    (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H))
    (hk : DenseRange (fun b : N.toStarSubalgebra => b.val n.ξ))
    (ht : tomitaCoreRange n)
    (hs : ∀ a, vecForm n.ξ (θ a).val = vecForm m.ξ a.val)
    (he : ∀ g a, θ (α g a) = β g (θ a)) :
    actionValue (modularPair m) (concretePredual M) α =
      actionValue (modularPair n) (concretePredual N) β ∧
    ∀ {Z : AlgebraData} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      {z : VectorPairing Z L} {l : StrongDual ℂ W ≃ₗᵢ[ℂ] Z}
      {γ : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z)}
      (c : CenterRestriction (modularPair m) (concretePredual M) α z l γ),
      ∃ c' : CenterRestriction (modularPair n) (concretePredual N) β z l γ,
        normalizedActionValue (modularPair m) (concretePredual M) α z l γ c =
        normalizedActionValue (modularPair n) (concretePredual N) β z l γ c' := by
  exact spectral_conjugacy m n θ α β ha hb hd
    (spectral_span_transport m ha n θ hb hd hk ht hs) hs he

end
end Entropy
