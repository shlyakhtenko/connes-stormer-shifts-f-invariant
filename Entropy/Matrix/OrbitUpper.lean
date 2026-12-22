import Entropy.Matrix.OrbitRight
import Entropy.Matrix.Rates

namespace Entropy
open Matrix Finset
noncomputable section
variable {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  {M : AlgebraData} (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (r : M →ₗ[ℂ] (H →L[ℂ] H))
  (h1 : r 1 = 1) (hm : ∀ x y, r (x*y) = r y * r x) (hs : ∀ x, r (star x) = star (r x))

open VonNeumannAlgebra
variable [Nontrivial H] [Fintype ι] (v : H) (hv : ‖v‖ = 1)
  (W : FreeGroup ι → VonNeumannAlgebra H)
  (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)

omit [Nontrivial H] [Fintype ι] in
include h1 hm hs in
theorem right_mass (B : Finset (FreeGroup ι)) (a : Config B I) :
    (vecForm v (r (orbitWord α P B a))).re =
      branchMass (rightBlock α P r h1 hm hs B) v a := by
  let Q := rightBlock α P r h1 hm hs B
  let x := projectionAtom Q a
  have he : star x * x = x := by
    unfold x
    rw [projection_adjoint,projection_ortho,if_pos rfl]
  change (vecForm v x).re = ‖x v‖^2
  conv_lhs => rw [← he]
  simp [vecForm,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

set_option maxHeartbeats 600000 in
include hv hw hc h1 hm hs in
theorem orbit_upper [Nonempty I] (N : VonNeumannAlgebra H)
    (hn : sSup (Set.range (fun B => partitionAlgebra (rightBlock α P r h1 hm hs B))) = N)
    (hn' : N = (N ⊔ sitesJoin W Set.univ).commutant)
    (hy : ∀ B a, ∃ y ∈ sitesJoin W Set.univ, y v = r (orbitWord α P B a) v ∧ star y = y)
    {J : Finset (FreeGroup ι) → Type} [∀ A, Fintype (J A)] [∀ A, DecidableEq (J A)]
    [∀ A, Nonempty (J A)]
    (p : VectorPairing M H) (u : ChannelFamily M J)
    (hi : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (hu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (g : ∀ A, Matrix (J A) (J A) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hg : ∀ A : Finset (FreeGroup ι), representsFactor (sitesJoin W A) (g A))
    (hp : ∀ A i j x, p.form (u.ch A (single j i 1)) x =
      vecForm v (siteUnit (g A) j i * r x))
    (h : ℝ) (hd : ∀ A, vonEntropy (vectorDensity (g A) v hv) = size A * h) :
    orbitRate α (fun x => vecForm v (r x)) P ≤ (h : EReal) := by
  let Q := rightBlock α P r h1 hm hs
  have he (A B : Finset (FreeGroup ι)) (i j : J A) (a b : Config B I) :
      p.form (u.ch A (single j i 1)) ((orbitChannels α P).ch B (single a b 1)) =
        if a = b then vecForm v (siteUnit (g A) j i * projectionAtom (Q B) a) else 0 := by
    have hw' : (orbitChannels α P).ch B (single a b 1) =
        if a = b then orbitWord α P B a else 0 := orbit_single α P a b
    rw [hw']
    split
    · exact hp A i j _
    exact map_zero _
  have ht := channel_upper v hv W hw hc Q N (right_refines α P r h1 hm hs) hn
    (right_trivial α P r h1 hm hs) hn' hy p u (orbitChannels α P) α hi hu (orbit_translates α P)
    g hg he (right_trivial_entropy α P r h1 hm hs v hv)
  unfold orbitRate
  simp_rw [right_mass α P r h1 hm hs v]
  simp_rw [hd] at ht
  exact ht.trans_eq (bernoulli_f h)

end
end Entropy
