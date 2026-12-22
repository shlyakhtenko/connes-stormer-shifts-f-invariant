import Entropy.Matrix.LiftOrbit

namespace Entropy
open Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I] {M : AlgebraData}
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)


variable {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)
  (hr : ∀ a, ρ a ∈ stateCentralizer N m.ξ)
  (hi : Function.Injective ρ)
  (ho : ∀ x ∈ stateCentralizer N m.ξ, ∃ a, ρ a = x)
  (hg : generatesMASA α (fun a => vecForm m.ξ (ρ a)) P)
  (hd : DenseRange (fun a : N.toStarSubalgebra => a.val m.ξ))
  (ht : ∀ a ∈ N, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen N m.ξ t x →
      vecForm m.ξ (a*x) = vecForm m.ξ (x*a)) → a ∈ stateCentralizer N m.ξ)
  (hs : ∀ x ∈ N.commutant, mirror m x ∈ N)


variable [Fintype ι] [Nontrivial H] [Nontrivial M]
  (β : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N))
  (e : M →⋆ₐ[ℂ] (vnData N).carrier)
  (he : ∀ g a, β g (e a) = e (α g a)) (hv : ∀ a, (e a).val = ρ a)
  (hcopy : ∀ x ∈ stateCentralizer N m.ξ, mirror m (star x) m.ξ = x m.ξ)

set_option maxHeartbeats 900000 in
include ha hr hi ho hg hd ht hs he hv hcopy in
theorem lifted_upper
    (W : FreeGroup ι → VonNeumannAlgebra H)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (hW : sitesJoin W Set.univ = N)
    {J : Finset (FreeGroup ι) → Type} [∀ A, Fintype (J A)] [∀ A, DecidableEq (J A)]
    [∀ A, Nonempty (J A)] (u : ChannelFamily (vnData N) J)
    (hinv : ∀ g a b, (modularPair m).form (β g a) (β g b) = (modularPair m).form a b)
    (hu : ∀ g, Translates u (Equiv.mulLeft g) (β g))
    (g : ∀ A, Matrix (J A) (J A) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hchart : ∀ A : Finset (FreeGroup ι), representsFactor (sitesJoin W A) (g A))
    (hp : ∀ A i j, (u.ch A (Matrix.single i j 1)).val = siteUnit (g A) i j)
    (hnorm : ‖m.ξ‖ = 1) (h : ℝ)
    (hdens : ∀ A, vonEntropy (vectorDensity (g A) m.ξ hnorm) = size A * h) :
    orbitRate α (fun x => vecForm m.ξ (ρ x)) P ≤ (h : EReal) := by
  letI : Nonempty I := partition_nonempty α P
  let L := liftOrbit α P β e he
  let r := oppositeAction m
  let Q := rightBlock β L r (opposite_one m) (opposite_mul m) (opposite_star m)
  let D := sSup (Set.range (fun A => partitionAlgebra (Q A)))
  have hq (A) (i : Config A I) : projectionAtom (Q A) i =
      mirror m (ρ (orbitWord α P A i)) := by
    change mirror m (star (orbitWord β (liftOrbit α P β e he) A i).val) = _
    rw [lift_orbit_word,hv,← map_star,orbit_adj]
  have hD : D = (D ⊔ sitesJoin W Set.univ).commutant := by
    rw [hW]
    exact orbit_complement ρ α P m ha hr hi ho hg hd ht hs Q hq
  have hy (A) (i : Config A I) : ∃ y ∈ sitesJoin W Set.univ,
      y m.ξ = r (orbitWord β L A i) m.ξ ∧ star y = y := by
    let a := orbitWord α P A i
    have had : star (ρ a) = ρ a := by rw [← map_star,orbit_adj]
    rw [hW]
    refine ⟨ρ a,((stateCentralizer_iff N m.ξ _).mp (hr a)).1,?_,had⟩
    change ρ a m.ξ = projectionAtom (Q A) i m.ξ
    rw [hq]
    simpa only [had] using (hcopy _ (hr a)).symm
  have hform (A i j) (x : (vnData N).carrier) :
      (modularPair m).form (u.ch A (Matrix.single j i 1)) x =
        vecForm m.ξ (siteUnit (g A) j i * r x) := by
    rw [modular_formula]
    erw [ha,ha]
    rw [hp]
    change ⟪m.ξ,siteUnit (g A) j i (m.J (star x.val m.ξ))⟫_ℂ =
      ⟪m.ξ,siteUnit (g A) j i (m.J (star x.val (m.J m.ξ)))⟫_ℂ
    rw [m.fixed]
  have heq (a : M) : vecForm m.ξ (r (e a)) = vecForm m.ξ (ρ a) := by
    change ⟪m.ξ,mirror m (star (e a).val) m.ξ⟫_ℂ = _
    rw [hv,hcopy _ (hr a)]
    rfl
  rw [← lift_orbit_rate α P β e he _ (fun x => vecForm m.ξ (r x)) heq]
  exact orbit_upper β L r (opposite_one m) (opposite_mul m) (opposite_star m) m.ξ hnorm W hw hc
    D rfl hD hy (modularPair m) u hinv hu g hchart hform h hdens

end
end Entropy
