import Entropy.Matrix.Symmetry
import Entropy.Matrix.Retract

namespace Entropy
open Filter Topology
noncomputable section
variable {M N T : AlgebraData} {G : Type} [Group G]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {e : StrongDual ℂ X ≃ₗᵢ[ℂ] M} {f' : StrongDual ℂ Y ≃ₗᵢ[ℂ] N}
  {α : G →* (M ≃⋆ₐ[ℂ] M)} {β : G →* (N ≃⋆ₐ[ℂ] N)}
  {S : TensorSystem G T} {φ : Channel T M} (θ : M ≃⋆ₐ[ℂ] N)

def transportChannel {A : AlgebraData} (w : Channel A M) : Channel A N :=
  (homChannel (A := M) (B := N) θ).comp w

theorem transport_generating (hg : Generating e S α φ)
    (he : ∀ g a, θ (α g a) = β g (θ a))
    (hn : ∀ y : Y, ∃ x : X, ∀ a : M, f'.symm (θ a) y = e.symm a x) :
    Generating f' S β (transportChannel θ φ) := by
  obtain ⟨h₁,h₂⟩ := (generating_iff_net e S α φ).mp hg
  apply (generating_iff_net f' S β _).mpr
  constructor
  · intro g a
    change θ (φ (S.shift g a)) = β g (θ (φ a))
    rw [h₁,he]
  intro D u
  obtain ⟨I,o,ne,q,hq⟩ := h₂ D (transportChannel θ.symm u)
  refine ⟨I,o,ne,q,?_⟩
  intro a y
  obtain ⟨x,hx⟩ := hn y
  have h := hq a x
  change Tendsto _ _ (𝓝 (e.symm (θ.symm (u a)) x)) at h
  rw [← hx,StarAlgEquiv.apply_symm_apply] at h
  apply h.congr'
  exact Eventually.of_forall fun i => (hx _).symm

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (p : VectorPairing M H) (q : VectorPairing N K)
  (hp : ∀ a b, q.form (θ a) (θ b) = p.form a b)
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]
  (u : Channel (fullMatrix ι) M)

include hp in
theorem transport_joint (v : Channel (fullMatrix κ) M) :
    jointDensity q (transportChannel θ u) (transportChannel θ v) = jointDensity p u v := by
  apply density_ext
  ext i j
  exact hp (u (Matrix.single j.1 i.1 1)) (v (Matrix.single i.2 j.2 1))

include hp in
theorem transport_tests :
    matrixTestValues q (transportChannel θ u) = matrixTestValues p u := by
  ext x
  constructor
  · rintro ⟨γ,fg,dg,ng,v,rfl⟩
    refine ⟨γ,fg,dg,ng,transportChannel θ.symm v,?_⟩
    have he : transportChannel θ (transportChannel θ.symm v) = v := by
      apply channel_ext
      intro a
      exact θ.apply_symm_apply (v a)
    rw [← transport_joint θ p q hp u (transportChannel θ.symm v),he]
  · rintro ⟨γ,fg,dg,ng,v,rfl⟩
    refine ⟨γ,fg,dg,ng,transportChannel θ v,?_⟩
    rw [transport_joint θ p q hp]

end
end Entropy
