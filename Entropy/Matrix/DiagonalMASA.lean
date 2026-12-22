import Entropy.Matrix.DiagonalClosure
import Entropy.Matrix.AbelianInvariant
import Entropy.Matrix.Bernoulli

namespace Entropy
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I]
  {T M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
  (j : ∀ A : Finset (FreeGroup ι), Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)
  (hw : ∀ A i, ρ (orbitWord α P A i) = π (j A (single i i 1)))

omit [Fintype ι] in
theorem commute_orbit_word (a : M) (ha : commutesOrbit α P a)
    (A : Finset (FreeGroup ι)) (i : Config A I) : Commute a (orbitWord α P A i) := by
  unfold orbitWord tensorWord
  apply noncommProd_commute
  intro g hg
  rw [wordEntry,dif_pos hg]
  exact ha _ _

include hw in
omit [Fintype ι] in
theorem product_diagonal_generates (hd : Dense (⋃ A, Set.range (j A)))
    (hg : DenseRange (fun x => π x ξ))
    (m : ModularModel (vnData (normalClosure π)) H) (hm : m.ξ = ξ)
    (hact : ∀ (a : (normalClosure π).toStarSubalgebra) x, m.act a x = a.val x)
    (hi : Function.Injective ρ) (hc : ∀ x, ρ x ∈ stateCentralizer (normalClosure π) ξ) :
    generatesMASA α (fun x => ⟪ξ,ρ x ξ⟫_ℂ) P := by
  have hn (x) := ((stateCentralizer_iff (normalClosure π) ξ _).mp (hc x)).1
  have hcomm (a) (ha : commutesOrbit α P a) (A) (i : Config A I) :
      Commute (ρ a) (π (j A (single i i 1))) := by
    rw [← hw]
    exact (commute_orbit_word α P a ha A i).map ρ
  have hcl (a) (ha : commutesOrbit α P a) : ρ a ξ ∈ closure (localDiagonalVectors π ξ j) :=
    local_diagonal_dense π ξ j hd hg (fun A i => by rw [← hw]; exact hc _) _ (hn a) (hcomm a ha)
  constructor
  · intro a b ha hb
    apply hi
    rw [map_mul,map_mul]
    exact (diagonal_commutation π ξ j m hm hact hg _ (hc b) (hcomm b hb) _
      (hn a) (hcl a ha)).eq
  intro a ha ε hε
  obtain ⟨v,⟨A,c,rfl⟩,h⟩ := Metric.mem_closure_iff.mp (hcl a ha) (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨A,c,?_⟩
  let y := ∑ i, c i • orbitWord α P A i
  have hy : ρ y = π (j A (diagonal c)) := by
    unfold y
    rw [diagonal_sum,map_sum,map_sum]
    simp only [map_smul,hw]
  change (⟪ξ,ρ (star (a-y) * (a-y)) ξ⟫_ℂ).re < ε
  rw [map_mul,map_star,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,map_sub,hy,ContinuousLinearMap.sub_apply]
  rw [dist_eq_norm] at h
  refine lt_of_eq_of_lt (inner_self_eq_norm_sq (𝕜 := ℂ) (ρ a ξ - π (j A (diagonal c)) ξ)) ?_
  exact (Real.lt_sqrt (norm_nonneg _)).mp h

include hw in
theorem product_diagonal_rate (q : I → ℝ) (ht : ∑ i, q i = 1)
    (hp : ∀ A i, ⟪ξ,π (j A (single i i 1)) ξ⟫_ℂ = configMass (fun t => (q t : ℂ)) i) :
    orbitRate α (fun x => ⟪ξ,ρ x ξ⟫_ℂ) P = (spectralSum q : EReal) := by
  unfold orbitRate
  refine Eq.trans ?_ (bernoulli_f (ι := ι) (spectralSum q))
  congr 1
  funext A
  refine Eq.trans ?_ (word_mass_entropy q ht A)
  simp only [hw,hp,configMass,← Complex.ofReal_prod,Complex.ofReal_re]

end
end Entropy
