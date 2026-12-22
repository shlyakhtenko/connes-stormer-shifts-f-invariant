import Entropy.Matrix.DomainPair
namespace Entropy
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 170000
attribute [local instance] vpGroup vpSpace
variable {G I J : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] {M : AlgebraData}
  (ω : M →ₚ[ℂ] ℂ) (α : G →* (M ≃⋆ₐ[ℂ] M))
  (y : ChannelFamily M (fun A : Finset G => Config A I))
  (z : ChannelFamily M (fun A : Finset G => Config A J))
  (w : ∀ A B : Finset G, Channel (fullMatrix (Config A I × Config B J)) M)
  (hw : ∀ A B i j, w A B (single i j 1) =
    y.ch A (single i.1 j.1 1) * z.ch B (single i.2 j.2 1))

theorem domain_realize (ht : ∀ a b, ω (a*b) = ω (b*a)) (h₁ : ω 1 = 1)
    (hi : ∀ g a, ω (α g a) = ω a)
    (ty : domainConfigCovariant α y) (tz : domainConfigCovariant α z)
    {K : Finset G → Type} (r : ∀ A, Config A I × Config A J → K A)
    (hr : ∀ A, DomainBlock (fun i j => w A A (single i j 1)) (r A)) :
    let π := ω.gnsStarAlgHom
    let N := generatedVN (domainLocals (domainFamily y z w hw) π)
    ∃ (β : G →* (vnData N ≃⋆ₐ[ℂ] vnData N)) (s : FaithfulNormalState N)
      (Y : ChannelFamily (vnData N) (fun A : Finset G => Config A I))
      (Z : ChannelFamily (vnData N) (fun A : Finset G => Config A J))
      (W : ∀ A B : Finset G, Channel (fullMatrix (Config A I × Config B J)) (vnData N)),
      (∀ a : N.toStarSubalgebra, s.ρ a = ⟪cyclicVector ω,a.val (cyclicVector ω)⟫_ℂ) ∧
      (∀ a b, s.ρ (a*b) = s.ρ (b*a)) ∧ (∀ g a, s.ρ (β g a) = s.ρ a) ∧
      (∀ g (a : N.toStarSubalgebra), (β g a : N.toStarSubalgebra).val =
        (cyclicShift ω α hi g).conjStarAlgEquiv a.val) ∧
      (∀ A x, (Y.ch A x : N.toStarSubalgebra).val = π (y.ch A x)) ∧
      (∀ A x, (Z.ch A x : N.toStarSubalgebra).val = π (z.ch A x)) ∧
      (∀ g, Translates Y (Equiv.mulLeft g) (β g)) ∧
      (∀ g, Translates Z (Equiv.mulLeft g) (β g)) ∧
      (∀ A B i j, W A B (single i j 1) =
        Y.ch A (single i.1 j.1 1) * Z.ch B (single i.2 j.2 1)) ∧
      ∃ (S : TensorSystem G (infiniteMatrixAlgebra G (I × J)))
        (φ : Channel (infiniteMatrixAlgebra G (I × J)) (vnData N))
        (c : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I × Config A J)),
        Generating (concretePredual N) S β φ ∧
        ∀ A, W A A = projectedRestriction S c φ A := by
  intro π N
  let l := domainFamily y z w hw
  let ξ := cyclicVector ω
  let U := cyclicShift ω α hi
  have hU := domain_rep_stable ω α hi l (domain_pair_translates α y z w hw ty tz)
  let β := vnAction N U hU
  obtain ⟨hn,hξ,hs,tr⟩ := domain_rep_trace ω l ht h₁
  let s := faithfulVector N ξ hξ hs
  have h (A X) : π (w A A X) ∈ N := subset_generatedVN (domainLocals l π) ⟨A,X,rfl⟩
  obtain ⟨hy,hz⟩ := domain_lift_marginals π N y z w hw h
  obtain ⟨Y,hY,sy⟩ := domain_lift_family π N hn y hy
  obtain ⟨Z,hZ,sz⟩ := domain_lift_family π N hn z hz
  obtain ⟨W,hW,hw'⟩ := domain_lift_joint π N hn y z w hw h Y Z hY hZ
  have cy := domain_covariant_lift α y π N U hU ty (cyclicShift_covariant ω α hi) Y hY sy
  have cz := domain_covariant_lift α z π N U hU tz (cyclicShift_covariant ω α hi) Z hZ sz
  refine ⟨β,s,Y,Z,W,fun _ => rfl,fun a b => tr _ a.property _ b.property,
    domain_trace_invariant N ξ U hU (cyclicShift_fixed ω α hi),fun _ _ => rfl,hY,hZ,
    domain_config_translates β Y cy,domain_config_translates β Z cz,hw',?_⟩
  obtain ⟨S,φ,c,he,hc⟩ := domain_pair_extension β Y Z W hw' cy cz
  let L := domainFamily Y Z W hw'
  refine ⟨S,φ,c,domain_generating N ξ L β S φ c he hc r
    (fun A => domain_rep_block N π _ _ (hW A A) _ (hr A)) hξ hs tr ?_,hc⟩
  apply generatedVN_le
  rintro _ ⟨A,X,rfl⟩
  exact subset_generatedVN (domainLocals L N.toStarSubalgebra.subtype) ⟨A,X,hW A A X⟩
end
end Entropy
