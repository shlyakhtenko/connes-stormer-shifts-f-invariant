import Entropy.Matrix.DomainConfig
import Entropy.Matrix.DomainRepresentation
import Entropy.Matrix.DomainLift
namespace Entropy
open Matrix Finset MeasureTheory
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] vpGroup vpSpace
variable {G I J : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] {M : AlgebraData}
  (α : G →* (M ≃⋆ₐ[ℂ] M))
  (y : ChannelFamily M (fun A : Finset G => Config A I))
  (z : ChannelFamily M (fun A : Finset G => Config A J))
  (w : ∀ A B : Finset G, Channel (fullMatrix (Config A I × Config B J)) M)
  (hw : ∀ A B i j, w A B (single i j 1) =
    y.ch A (single i.1 j.1 1) * z.ch B (single i.2 j.2 1))

theorem domain_config_translates (hy : domainConfigCovariant α y) (g : G) :
    Translates y (Equiv.mulLeft g) (α g) :=
  fun A => ⟨mapConfig _ A,hy.2 g A⟩

include hw in
theorem domain_pair_translates (hy : domainConfigCovariant α y) (hz : domainConfigCovariant α z)
    (g : G) : Translates (domainFamily y z w hw) (Equiv.mulLeft g) (α g) := by
  intro A
  let f := Equiv.mulLeft g
  refine ⟨Equiv.prodCongr (mapConfig f A) (mapConfig f A),?_⟩
  intro a b
  change w _ _ (single (mapConfig f A a.1,mapConfig f A a.2) (mapConfig f A b.1,mapConfig f A b.2) 1) =
    α g (w A A (single a b 1))
  rw [hw,hw,map_mul,hy.2 g A a.1 b.1,hz.2 g A a.2 b.2]

include hw in
theorem domain_pair_extension (hy : domainConfigCovariant α y) (hz : domainConfigCovariant α z) :
    ∃ (S : TensorSystem G (infiniteMatrixAlgebra G (I × J)))
      (φ : Channel (infiniteMatrixAlgebra G (I × J)) M)
      (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I × Config A J)),
      (∀ g x, φ (S.shift g x) = α g (φ x)) ∧
      (∀ A, w A A = projectedRestriction S r φ A) := by
  letI : MeasurableSpace (I × J) := ⊤
  letI : MeasurableSingletonClass (I × J) := ⟨fun _ => trivial⟩
  let ν := Measure.dirac (Classical.arbitrary (I × J))
  letI : Nontrivial (infiniteMatrixAlgebra G (I × J)).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg (matrixProductState ν G) h
    have h1 : matrixProductState ν G 1 = 1 := productFunctional_one ν G
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  obtain ⟨S,⟨b,_⟩,_⟩ := infinite_matrix_shift G (I × J)
  refine ⟨S,domain_extend S b (domainFamily y z w hw) α (domainConfig I J) ?_ ?_⟩
  · intro A B C h e a b
    rw [domain_config_merge]
    simp only [domainFamily,moduleSplit,Equiv.coe_fn_mk,hy.1 h e,hz.1 h e]
  intro g A a b
  let f := Equiv.mulLeft g
  change w _ _ (single (domainConfig I J _ (mapConfig f A a)) (domainConfig I J _ (mapConfig f A b)) 1) =
    α g (w A A (single (domainConfig I J A a) (domainConfig I J A b) 1))
  rw [domain_config_shift,domain_config_shift,hw,hw,map_mul,
    hy.2 g A (domainConfig I J A a).1 (domainConfig I J A b).1,
    hz.2 g A (domainConfig I J A a).2 (domainConfig I J A b).2]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (N : VonNeumannAlgebra H)
  (U : G →* (H ≃ₗᵢ[ℂ] H)) (hu : ∀ g a, a ∈ N ↔ (U g).conjStarAlgEquiv a ∈ N)

theorem domain_covariant_lift (hy : domainConfigCovariant α y)
    (hp : ∀ g x, (U g).conjStarAlgEquiv (π x) = π (α g x))
    (v : ChannelFamily (vnData N) (fun A : Finset G => Config A I))
    (hv : ∀ A x, (v.ch A x : N.toStarSubalgebra).val = π (y.ch A x))
    (hs : ∀ {A B C} (d : Disjoint A B) (e : A ∪ B = C), v.split d e = y.split d e) :
    domainConfigCovariant (vnAction N U hu) v := by
  refine ⟨fun d e => (hs d e).trans (hy.1 d e),?_⟩
  intro g A a b
  apply Subtype.ext
  let f := Equiv.mulLeft g
  change (v.ch _ (single (mapConfig f A a) (mapConfig f A b) 1) : N.toStarSubalgebra).val =
    (U g).conjStarAlgEquiv (v.ch A (single a b 1) : N.toStarSubalgebra).val
  rw [hv,hv,hp,hy.2 g A a b]
end
end Entropy
