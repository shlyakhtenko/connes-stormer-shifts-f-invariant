import Entropy.Matrix.CentralLimits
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

theorem central_projection {G : Type} (W : G → VonNeumannAlgebra K) (V : Set G)
    (hg : DenseRange (fun a => π a ξ)) (ho : oppositeCyclic (normalClosure π) ξ)
    (hg' : DenseRange (fun a => δ a m.ξ)) (ho' : oppositeCyclic (normalClosure δ) m.ξ)
    (hc : ∀ a y, Commute (X.act a) (Z.act y))
    (hv : ∀ a, X.act (centralElement (normalClosure π) ξ a) Ω = rightCentral δ m Y Z (θ a) Ω)
    (hd : Dense (Submodule.span ℂ {z | ∃ a, ∃ b, Y b (ρ a Ω) = z} : Set L))
    (ha : ∀ u ∈ unitary (K →L[ℂ] K), u ∈ stateCentralizer (normalClosure δ) m.ξ →
      u ∈ sitesJoin W V →
      ∃ w : ℕ → (stateCentralizer (normalClosure δ) m.ξ).toStarSubalgebra, (∀ n, ‖w n‖ ≤ 1) ∧
      (∀ n, ∃ A : Finset G, ↑A ⊆ V ∧ (w n).val ∈ sitesJoin W A) ∧
      Tendsto (fun n => ‖(u-(w n).val) m.ξ‖) atTop (𝓝 0)) :
    let σ := rightCentral δ m Y Z
    mirrorProjection (fun a => X.act (centralElement _ ξ a)) (fun a => σ (θ a))
      {a | (θ a).val ∈ sitesJoin W V} =
      localMirror (testLeft _ ξ _ _ θ W X.act) (testRight _ ξ _ _ θ W σ) LocalTest.support V := by
  intro σ
  unfold localMirror mirrorProjection
  congr 1
  apply le_antisymm
  · intro v hv' i hi
    exact hv' i.elem (sitesJoin_mono W hi i.local_mem)
  intro v hv' a h
  have he := central_extension _ m.ξ W V (sourceMirror π δ m θ X) (targetMirror δ m Y Z)
    ha (central_limits π δ m θ X Y Z hg ho hg' ho' hc hv hd) v (by
      intro b A hA hb
      let i : LocalTest _ ξ _ _ θ W := ⟨A,θ.symm b,by rwa [θ.apply_symm_apply]⟩
      have hi := hv' i hA
      change X.act (centralElement _ ξ (θ.symm b)) v = σ (θ (θ.symm b)) v at hi
      rw [θ.apply_symm_apply] at hi
      exact hi) (θ a) h
  change X.act (centralElement _ ξ (θ.symm (θ a))) v = σ (θ a) v at he
  rw [θ.symm_apply_apply] at he
  exact he
end
end Entropy
