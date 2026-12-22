import Entropy.Matrix.CentralActions
import Entropy.Matrix.CentralExtension
namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
set_option maxHeartbeats 1700000
variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {A B : AlgebraData} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (δ : B →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure δ)) K) {ξ : H} {Ω : L}
  (θ : (stateCentralizer (normalClosure π) ξ).toStarSubalgebra ≃⋆ₐ[ℂ]
    (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra)
  {ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)} (X : NormalRealization π ρ ξ Ω)
  (Y : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L))
  (Z : NormalRealization (oppositeChart m δ) Y m.ξ Ω)

theorem central_limits
    (hg : DenseRange (fun a => π a ξ)) (ho : oppositeCyclic (normalClosure π) ξ)
    (hg' : DenseRange (fun a => δ a m.ξ)) (ho' : oppositeCyclic (normalClosure δ) m.ξ)
    (hc : ∀ a y, Commute (X.act a) (Z.act y))
    (hv : ∀ a, X.act (centralElement (normalClosure π) ξ a) Ω = rightCentral δ m Y Z (θ a) Ω)
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ b, Y b (ρ a Ω) = z} : Set L))
    (w : ℕ → (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra)
    (u : (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra)
    (hw : ∀ n, ‖w n‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Tendsto (fun n => ‖(u.val-(w n).val) m.ξ‖) atTop (𝓝 0)) (v : L) :
    let F := sourceMirror π δ m θ X
    let D := targetMirror δ m Y Z
    Tendsto (fun n => F (w n) v) atTop (𝓝 (F u v)) ∧
      Tendsto (fun n => D (w n) v) atTop (𝓝 (D u v)) := by
  let C := (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra
  let F := sourceMirror π δ m θ X
  let D := targetMirror δ m Y Z
  have e (a : C) : F a Ω = D a Ω := by
    have h := hv (θ.symm a)
    rw [θ.apply_symm_apply] at h
    exact h
  have hD : Tendsto (fun n => ‖D u Ω - D (w n) Ω‖) atTop (𝓝 0) := by
    refine ht.congr fun n => ?_
    rw [← ContinuousLinearMap.sub_apply,← map_sub]
    exact (target_mirror_norm δ m Y Z (u-w n)).symm
  have hF : Tendsto (fun n => ‖F u Ω - F (w n) Ω‖) atTop (𝓝 0) := by
    simp only [e]; exact hD
  constructor
  · let f (a : C) := centralElement (normalClosure π) ξ (θ.symm a)
    have hb (a : C) : ‖f a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le θ.symm a
    exact marginal_limit π ρ X hg ho Y (fun b a => by rw [← Z.local_eq]; exact hc a _)
      hd (fun n => f (w n)) (f u) (fun n => (hb _).trans (hw n)) ((hb _).trans hu) hF v
  · let d (a : C) := oppositeElement δ m (centralElement (normalClosure δ) m.ξ a)
    have hb (a : C) : ‖d a‖ ≤ ‖a‖ := opposite_element_norm δ m (centralElement _ _ a)
    have hd' : Dense (Submodule.span ℂ {z | ∃ b, ∃ a, ρ a (Y b Ω) = z} : Set L) := by
      apply hd.mono
      apply Submodule.span_mono
      rintro _ ⟨a,b,rfl⟩
      refine ⟨b,a,?_⟩
      rw [← X.local_eq,← Z.local_eq]
      exact DFunLike.congr_fun (hc _ _).eq Ω
    exact marginal_limit _ Y Z (opposite_chart_cyclic m δ hg') (opposite_chart_separating δ m ho')
      ρ (fun a y => by rw [← X.local_eq]; exact (hc _ y).symm)
      hd' (fun n => d (w n)) (d u) (fun n => (hb _).trans (hw n)) ((hb _).trans hu) hD v
end
end Entropy
