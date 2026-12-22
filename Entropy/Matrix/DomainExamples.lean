import Entropy.Matrix.DomainProduct
import Entropy.Matrix.DomainExample
namespace Entropy
open Matrix Finset MeasureTheory
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance] vpGroup vpSpace
variable {ι I : Type} [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]
local notation "G" => FreeGroup ι

theorem domain_trace_product {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : VonNeumannAlgebra H) (ξ : H) (hξ : ⟪ξ,ξ⟫_ℂ = 1)
    (i : ι) (hr : 1 < Fintype.card ι) (q : I → ℝ)
    (hν : ∀ a, 0 < q a) (hsum : ∑ a, q a = 1) (hne : ¬ ∀ a b, q a = q b)
    (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V)) (m : ModularModel (vnData V) H)
    (ha : ∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x)
    (hi : ∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b)
    (ht : ∀ a b : V.toStarSubalgebra, (modularPair m).form a b = ⟪ξ,a.val (b.val ξ)⟫_ℂ)
    {T : AlgebraData} (S : TensorSystem G T) (φ : Channel T (vnData V))
    (hg : Generating (concretePredual V) S α φ)
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
    (v y : ChannelFamily (vnData V) (fun A : Finset G => Config A I))
    (hv : ∀ A, v.ch A = projectedRestriction S r φ A)
    (tv : ∀ g, Translates v (Equiv.mulLeft g) (α g))
    (hy : ∀ A, y.ch A = v.ch A) (ty : domainConfigCovariant α y)
    (hd : ∀ A, let D := jointDensity (modularPair m) (v.ch A) (v.ch A)
      vonEntropy (marginalA D) = size A * spectralSum q ∧ vonEntropy D = eigenEntropy q A ∧
      sInf (matrixTestValues (modularPair m) (v.ch A)) = -size A * spectralSum q + eigenEntropy q A)
    (hblock : ∀ A, DomainBlock (fun j k => y.ch A (single j k 1)) (fun j => blockWeight q j)) :
    domainProduct i α (vectorForm V ξ ξ) y := by
  let τ : vnData V →L[ℂ] ℂ := vectorForm V ξ ξ
  have hpair (a b : vnData V) : (modularPair m).form a b = τ (a*b) := ht a b
  have hn := modular_normal m (concretePredual V) (by
    intro x z
    obtain ⟨w,hw⟩ := vn_normal V x z
    refine ⟨w,fun a => ?_⟩
    erw [ha]
    exact hw a)
  have hpos (a : vnData V) : 0 ≤ τ (star a * a) := by
    change 0 ≤ ⟪ξ,star (a : V.toStarSubalgebra).val ((a : V.toStarSubalgebra).val ξ)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    change 0 ≤ (‖(a : V.toStarSubalgebra).val ξ‖ : ℂ)^2
    rw [← Complex.ofReal_pow,Complex.nonneg_iff]
    exact ⟨sq_nonneg _,rfl⟩
  have h₁ : τ 1 = 1 := hξ
  have tr (a b) : τ (a*b) = τ (b*a) := by rw [← hpair,← hpair,modular_symmetry]
  have inv (g a) : τ (α g a) = τ a := by
    have hh := hi g a 1
    rw [map_one,hpair,hpair,mul_one,mul_one] at hh
    exact hh
  obtain ⟨h₀,hb',hc'⟩ := domain_nonscalar_rates (modularPair m) v hr q hν hsum hne α tv hi hd
  refine domain_build_product i α τ y hr hpos h₁ tr inv ty (fun _ j => blockWeight q j)
    hblock (modularPair m) hpair
    (domain_exhausts (modularPair m) (concretePredual V) α S φ r y.ch (modular_symmetry m) hn hg (fun A => (hy A).trans (hv A)))
    ?_ ?_ ?_
  · rw [hy]; exact h₀
  · simpa only [hy] using hb'
  simpa only [hy] using hc'

def domainCentralizerProduct (i : ι) : Prop :=
  let T := infiniteMatrixAlgebra G I
  let p := matrixProductState ν G
  let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
  let τ := vectorForm V (cyclicVector p) (cyclicVector p)
  let q := fun j => ν.real {j}
  ∃ (U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
    (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (φ : Channel T (vnData V))
    (y : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
    implementsProductShift ν G U ∧
    (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val =
      (U g).conjStarAlgEquiv a.val) ∧
    (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveSite g x) ∧
    Generating (concretePredual V) S α φ ∧
    (∀ A j k, y.ch A (single j k 1) =
      φ (tensorWord (localUnits S.site S.commute (baseHom S b)) j k)) ∧
    (∀ A j k, (y.ch A (single j k 1) : V.toStarSubalgebra).val =
      p.gnsStarAlgHom (if blockWeight q j = blockWeight q k then
        tensorWord (localUnits S.site S.commute (baseHom S b)) j k else 0)) ∧
    domainProduct i α τ y

theorem domain_product_example (i : ι) (hr : 1 < Fintype.card ι)
    (hν : ∀ a, 0 < ν.real {a}) (hne : ¬ ∀ a b, ν.real {a} = ν.real {b}) :
    domainCentralizerProduct ν i := by
  let p := matrixProductState ν G
  let ξ := cyclicVector p
  let V := stateCentralizer (shiftClosure ν G) ξ
  let τ : vnData V →L[ℂ] ℂ := vectorForm V ξ ξ
  let q := fun j => ν.real {j}
  obtain ⟨U,hU⟩ := matrix_product_normal_shift ν G
  obtain ⟨S,b,P,hb,hP,φ,α,m,hα,hφ,hg,hξ,ha,hi,ht,r,v,hv,tv,hw,hd⟩ :=
    implemented_shift_data ν G hν U hU
  obtain ⟨y,hy,ty⟩ := domain_rechart S b φ α v hg.2.1 hw
  have hword (A j k) : y.ch A (single j k 1) =
      φ (tensorWord (localUnits S.site S.commute (baseHom S b)) j k) := by rw [hy,hw]
  have he (A j k) : (y.ch A (single j k 1) : V.toStarSubalgebra).val =
      p.gnsStarAlgHom (if blockWeight q j = blockWeight q k then
        tensorWord (localUnits S.site S.commute (baseHom S b)) j k else 0) := by
    rw [hword,hφ,hP]
  refine ⟨U,α,S,b,φ,y,hU,hα,hb,hg,hword,he,?_⟩
  have hnorm : ⟪ξ,ξ⟫_ℂ = 1 := by
    have h := domain_vector_eval p 1
    rw [map_one,ContinuousLinearMap.one_apply] at h
    exact h.trans (productFunctional_one ν G)
  exact domain_trace_product V ξ hnorm i hr q hν (by simp [q]) hne α m ha hi ht S φ hg r v y
    hv tv hy ty hd (domain_pinched_block S b V y p.gnsStarAlgHom q he)

/-- Appendix B. The scalar action has generators on both sides of the
domain boundary. The product has a generator, but none yields a difference. -/
theorem domain_examples (i : ι) (hr : 1 < Fintype.card ι)
    (hν : ∀ a, 0 < ν.real {a}) (hne : ¬ ∀ a b, ν.real {a} = ν.real {b}) :
    let μ := labelMeasure pointLaw ι
    let γ := inducedAction (label_preserving (ι := ι) pointLaw)
    realizesValue (probabilityPair μ) (functionPredual μ) γ 0 ∧
    domainUndefined (ι := ι) (probabilityPair μ) (functionPredual μ) γ ∧
    domainCentralizerProduct ν i := by
  obtain ⟨h,k⟩ := domain_scalar_example i hr
  exact ⟨h,k,domain_product_example ν i hr hν hne⟩
end
end Entropy
