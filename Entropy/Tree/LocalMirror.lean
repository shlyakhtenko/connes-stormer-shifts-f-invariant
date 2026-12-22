import Entropy.Tree.LocalProjection
import Entropy.Matrix.MirrorTail

namespace Entropy
open scoped InnerProductSpace
noncomputable section
variable {G A H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (X Y : A → H →L[ℂ] H) (supp : A → Finset G)

def localMirror (V : Set G) :=
  mirrorProjection X Y {a | ↑(supp a) ⊆ V}

theorem localMirror_fixed (V : Set G) (v : H) :
    localMirror X Y supp V v = v ↔ ∀ a, ↑(supp a) ⊆ V → X a v = Y a v :=
  Submodule.starProjection_eq_self_iff

theorem localMirror_projection : LocalProjection (localMirror X Y supp) := by
  refine ⟨fun _ => Submodule.inner_starProjection_left_eq_right _,?_,?_⟩
  · intro V v
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  intro V v
  simp only [localMirror_fixed]
  exact ⟨fun h F hf a ha => h a (ha.trans hf),fun h a ha => h (supp a) ha a (Set.Subset.refl _)⟩

omit [CompleteSpace H] in
theorem projection_transport (P D : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H)
    (hp : ∀ v w, ⟪P v,w⟫_ℂ = ⟪v,P w⟫_ℂ)
    (hd : ∀ v w, ⟪D v,w⟫_ℂ = ⟪v,D w⟫_ℂ)
    (hi : ∀ v, P (P v) = P v) (hj : ∀ v, D (D v) = D v)
    (h : ∀ v, P v = v ↔ D (U v) = U v) (v : H) :
    U (P v) = D (U v) := by
  have he : D (U (P v)) = U (P v) := (h _).mp (hi _)
  apply ext_inner_right ℂ
  intro w
  obtain ⟨z,hz⟩ := U.surjective (D w)
  have hz' : P z = z := (h _).mpr (by rw [hz,hj])
  rw [← he,hd,hd,← hz,U.inner_map_map,U.inner_map_map,hp,hz']

theorem localMirror_transport (e : G ≃ G) (σ : A ≃ A) (U : H ≃ₗᵢ[ℂ] H)
    (hs : ∀ a, (↑(supp (σ a)) : Set G) = e '' (↑(supp a) : Set G))
    (hx : ∀ a v, U (X a v) = X (σ a) (U v))
    (hy : ∀ a v, U (Y a v) = Y (σ a) (U v))
    (V : Set G) (v : H) :
    U (localMirror X Y supp V v) = localMirror X Y supp (e '' V) (U v) := by
  have h := localMirror_projection X Y supp
  apply projection_transport _ _ U (h.symm V) (h.symm _) (h.idem V) (h.idem _) _ v
  intro w
  rw [localMirror_fixed,localMirror_fixed]
  constructor
  · intro k b hb
    obtain ⟨a,rfl⟩ := σ.surjective b
    rw [hs,Set.image_subset_image_iff e.injective] at hb
    rw [← hx,← hy,k a hb]
  intro k a ha
  apply U.injective
  rw [hx,hy]
  exact k _ (by rw [hs]; exact Set.image_mono ha)

end
end Entropy
