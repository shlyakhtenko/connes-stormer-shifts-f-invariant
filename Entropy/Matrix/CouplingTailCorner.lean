import Entropy.Matrix.MirrorCorner
import Entropy.Matrix.TailWitness
import Entropy.Matrix.CouplingAverage
import Entropy.Matrix.MarginalExtension

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M B : VonNeumannAlgebra H) (ξ : H) {t : ℝ} {x : H →L[ℂ] H}

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem coupling_tail_corner [Nontrivial H] {G : Type} [DecidableEq G]
    (W : G → VonNeumannAlgebra K) (N : VonNeumannAlgebra K)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hπ : ∀ a, π a ∈ N)
    (hn : N ≤ (sitesJoin W Set.univ).commutant)
    (hsites : ∀ i j, i ≠ j → W i ≤ (W j).commutant)
    (hcyc : DenseRange (fun a : ((N ⊔ sitesJoin W Set.univ).commutant ⊔
      sitesJoin W Set.univ).toStarSubalgebra => a.val Ω))
    (hd : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (hφ : ∀ a, ⟪Ω,π a Ω⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ)
    (hsep : ∀ a ∈ M, a ξ = 0 → a = 0)
    (hx : stateEigen M ξ t x) (hx' : x ≠ 0)
    (ht : t ≠ 0)
    (hf : ∀ a ∈ stateCentralizer M ξ, a ∈ (stateCentralizer M ξ).commutant →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (B : Finset G → VonNeumannAlgebra H) (hb : ∀ F, B F ≤ stateCentralizer M ξ)
    (hm : ∀ F, ∀ u : M.toStarSubalgebra, u.val ∈ B F → u.val ∈ unitary (H →L[ℂ] H) →
      ∃ b ∈ unitary (K →L[ℂ] K), b ∈ sitesJoin W (↑F : Set G)ᶜ ∧ π u Ω = b Ω)
    (I : Finset G → Type) [∀ F, Fintype (I F)]
    (p : ∀ F, I F → H →L[ℂ] H) (hs : ∀ F, ∑ i, p F i = 1)
    (hp : ∀ F i, p F i ∈ stateCentralizer M ξ) (ha : ∀ F i, star (p F i) = p F i)
    (hi : ∀ F i, p F i*p F i = p F i) (hc : ∀ F i, p F i ∈ (B F).commutant)
    (hcomp : ∀ F i, ∀ a ∈ stateCentralizer M ξ, ∃ b ∈ B F, p F i*a*p F i = p F i*b) :
    ∃ F i j v, stateEigen M ξ t v ∧ v ≠ 0 ∧ star v*v = p F j ∧ v*star v = p F i ∧
      vecForm ξ (p F i) = (t:ℂ) * vecForm ξ (p F j) ∧
      ∀ b ∈ B F, v*(p F j*b)*star v = p F i*b := by
  let d : M.toStarSubalgebra := ⟨x,hx.1⟩
  have hne : π d Ω ≠ 0 := by
    intro h
    have he := hφ (star d*d)
    simp only [map_mul,map_star,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,h,inner_zero_right] at he
    apply hx'
    apply hsep x hx.1
    change 0 = ⟪ξ,(star x*x) ξ⟫_ℂ at he
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at he
    exact inner_self_eq_zero.mp he.symm
  obtain ⟨F,w,hw,hw'⟩ := tail_witness W N Ω hn hsites hcyc _ hne
  have hmatch : ∀ u : M.toStarSubalgebra, u.val ∈ B F → u.val ∈ unitary (H →L[ℂ] H) →
      ∃ b ∈ unitary (K →L[ℂ] K), (∀ a, π a*b = b*π a) ∧ π u Ω = b Ω ∧ π u w = b w := by
    intro u hu hU
    obtain ⟨b,hb',hmem,he⟩ := hm F u hu hU
    refine ⟨b,hb',fun a => ?_,he,hw' _ (hπ u) _ hmem he⟩
    exact (mem_commutant_iff.mp (hn (hπ a)) b
      (sitesJoin_mono W (Set.subset_univ _) hmem)).symm
  obtain ⟨z,hz,hz',hz''⟩ := coupling_average M (B F) ξ π Ω w hd hφ hsep (hb F) hx hw hmatch
  exact ⟨F,commuting_corner M (B F) ξ ht hf hz hz' hz'' (p F) (hs F) (hp F)
    (ha F) (hi F) (hc F) (hcomp F)⟩

end
end Entropy
