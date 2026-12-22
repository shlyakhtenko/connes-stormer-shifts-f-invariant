import Entropy.Matrix.GramUnitary
import Entropy.Matrix.LocalEigen
namespace Entropy
open VonNeumannAlgebra Filter
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)
variable {M ξ N η θ} {s : ℝ}

variable {G : Type} [Group G] (d : G →* ℝ) (L : ∀ g, HomogeneousLift M ξ N η θ (d g))

def spectralTotal (M : VonNeumannAlgebra H) (ξ : H) : Prop :=
  ∀ P : Submodule ℂ H, (∀ g (u : homogeneousSpace M ξ (d g)), u.val ξ ∈ P) →
    Dense (P : Set H)


theorem spectral_gram (hd : Function.Injective d)
    (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)
    (g h : G) (x : homogeneousSpace M ξ (d g)) (y : homogeneousSpace M ξ (d h)) :
    ⟪x.val ξ,y.val ξ⟫_ℂ = ⟪((L g).T x).val η,((L h).T y).val η⟫_ℂ := by
  by_cases e : h = g
  · subst h
    obtain ⟨b,hb,hb'⟩ := ((L g).inner x y).1
    have k := hφ b
    rw [← hb,← hb'] at k
    change ⟪η,star ((L g).T x).val (((L g).T y).val η)⟫_ℂ =
      ⟪ξ,star x.val (y.val ξ)⟫_ℂ at k
    simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at k
    exact k.symm
  · exact (eigen_orthogonal ξ M (u := x.val) (x := y.val) x.property y.property (hd.ne e)).trans
      (eigen_orthogonal η N (u := ((L g).T x).val) (x := ((L h).T y).val)
        ((L g).T x).property ((L h).T y).property (hd.ne e)).symm

theorem spectral_unitary (hd : Function.Injective d)
    (hφ : ∀ b, vecForm η (θ b).val = vecForm ξ b.val)
    (hx : spectralTotal d M ξ) (hy : spectralTotal d N η) :
    ∃ W : H ≃ₗᵢ[ℂ] K, ∀ g (x : homogeneousSpace M ξ (d g)), W (x.val ξ) = ((L g).T x).val η := by
  let I := Σ g, homogeneousSpace M ξ (d g)
  let X : I → H := fun p => p.2.val ξ
  let Y : I → K := fun p => ((L p.1).T p.2).val η
  have hX := hx (Submodule.span ℂ (Set.range X))
    (fun g x => Submodule.subset_span (Set.mem_range_self (f := X) ⟨g,x⟩))
  have hY := hy (Submodule.span ℂ (Set.range Y)) (by
    intro g y
    obtain ⟨x,rfl⟩ := (L g).T.surjective y
    exact Submodule.subset_span (Set.mem_range_self (f := Y) ⟨g,x⟩))
  obtain ⟨W,hW⟩ := gram_unitary X Y hX hY
    (fun p q => spectral_gram d L hd hφ p.1 q.1 p.2 q.2)
  exact ⟨W,fun g x => hW ⟨g,x⟩⟩

end
end Entropy
