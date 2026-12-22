import Entropy.Matrix.HomogeneousSpace
import Entropy.Matrix.MatchedSandwich

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)

theorem transfer_cover (P : VonNeumannAlgebra H) (Q : VonNeumannAlgebra K)
    (e : P.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    {v : H →L[ℂ] H} {w : K →L[ℂ] K}
    (hg : centralGraph P Q e (v*star v) (w*star w)) (hf : finiteCover P v) :
    finiteCover Q w := by
  obtain ⟨q,hq,hr⟩ := hg
  obtain ⟨n,a,ha⟩ := hf
  have h : ∑ i, a i*q*star (a i) = 1 := by
    apply Subtype.ext
    rw [hq] at ha
    exact (map_sum P.toStarSubalgebra.subtype (fun i => a i*q*star (a i)) Finset.univ).trans ha
  have he := congrArg e h
  simp only [map_sum,map_mul,map_star,map_one] at he
  refine ⟨n,fun i => e (a i),?_⟩
  rw [hr]
  exact (map_sum Q.toStarSubalgebra.subtype
    (fun i => e (a i)*e q*star (e (a i))) Finset.univ).symm.trans (congrArg Subtype.val he)

theorem homogeneous_equiv {v : H →L[ℂ] H} {w : K →L[ℂ] K}
    (ht : t ≠ 0) (hv : stateEigen M ξ t v) (hw : stateEigen N η t w)
    (hs : carriesSandwich _ _ θ (star v) (star w))
    (hf : finiteCover (stateCentralizer M ξ) v)
    (hg : finiteCover (stateCentralizer N η) w) :
    ∃ T : homogeneousSpace M ξ t ≃ₗ[ℂ] homogeneousSpace N η t,
      ∀ a, wordPair _ _ θ v w a.val (T a).val := by
  choose f h using fun a : homogeneousSpace M ξ t =>
    homogeneous_word M ξ N η θ w ht hv hf (x := a.val) a.property
  let T : homogeneousSpace M ξ t →ₗ[ℂ] homogeneousSpace N η t := {
    toFun := fun a => ⟨f a,(wordPair.homogeneous M ξ N η θ hv hw (h a)).2⟩
    map_add' := fun a b => Subtype.ext (wordPair.unique hs (h (a+b)) ((h a).add (h b)))
    map_smul' := fun r a => Subtype.ext (wordPair.unique hs (h (r • a)) ((h a).smul r)) }
  have hin : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro a ha
    have hh := wordPair.left_inner hs (h a) (h a)
    obtain ⟨b,hb,hb'⟩ := hh
    have hz : f a = 0 := congrArg Subtype.val ha
    rw [hz,mul_zero] at hb'
    have hzero : b = 0 := θ.injective (by rw [map_zero]; exact Subtype.ext hb'.symm)
    rw [hzero] at hb
    exact Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff _).mp hb)
  have hon : Function.Surjective T := by
    intro b
    obtain ⟨a,ha⟩ := homogeneous_word N η M ξ θ.symm v ht hw hg (x := b.val) b.property
    have hrev : wordPair _ _ θ v w a b.val := ha.reverse
    let a' : homogeneousSpace M ξ t := ⟨a,(wordPair.homogeneous M ξ N η θ hv hw hrev).1⟩
    exact ⟨a',Subtype.ext (wordPair.unique hs (h a') hrev)⟩
  exact ⟨LinearEquiv.ofBijective T ⟨hin,hon⟩,h⟩

end
end Entropy
