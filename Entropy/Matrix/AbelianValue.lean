import Entropy.Matrix.RestrictConjugacy
import Entropy.Matrix.ShiftValue
import Entropy.Matrix.TensorUpper
import Entropy.Matrix.AbelianLower
namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem simultaneous_shift_values_invariant (ι : Type) [DecidableEq ι] [Fintype ι] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra (FreeGroup ι) I
    let p := matrixProductState ν (FreeGroup ι)
    let ξ := cyclicVector p
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) ξ
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪ξ,a.val ξ⟫_ℂ
    let N := shiftClosure ν (FreeGroup ι)
    let ψ := fun x : N.toStarSubalgebra => ⟪ξ,x.val ξ⟫_ℂ
    ∃ (S : TensorSystem (FreeGroup ι) T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (φ : Channel T (vnData V)) (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) ∧ Generating (concretePredual V) S α φ ∧
      (∃ Q : OrbitPartition (κ := ι) α I,
        (∀ A i, (orbitWord α Q A i : V.toStarSubalgebra).val =
          p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) ∧
        generatesMASA α τ Q ∧ orbitRate α τ Q = (spectralSum q : EReal)) ∧
      abelianInvariant α τ = (spectralSum q : EReal) ∧
      (∀ g a, τ (α g a) = τ a) ∧
      ∃ (γ : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N)) (m : ModularModel (vnData N) p.GNS),
        Nonempty (CentralizerAction γ ψ α τ) ∧
        Generating (concretePredual N) S γ (shiftInclusion ν (FreeGroup ι)) ∧
        m.ξ = ξ ∧ (∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x) ∧
        MatrixShiftValues ν N m γ := by
  intro T p ξ V q τ N ψ
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift (FreeGroup ι) I
  obtain ⟨U,hf,hu,hN⟩ := matrix_product_normal_shift ν (FreeGroup ι)
  have h1 : p 1 = 1 := productFunctional_one ν (FreeGroup ι)
  letI : Nontrivial (infiniteMatrixAlgebra (FreeGroup ι) I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  choose w hw' using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let s := localUnits S.site S.commute (baseHom S b)
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord s i k := hw' A i k
  have hr (A) : (j A).range = (S.incl A).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨w A x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (w A).surjective x
      exact ⟨y,rfl⟩
  have hd' : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  let π : T →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := p.gnsStarAlgHom
  have hq (i : I) : rootMass ν i ≠ 0 := (Real.sqrt_pos.mpr (hν i)).ne'
  have hw (a : T) : ⟪ξ,π a ξ⟫_ℂ = p a := by
    simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] using cyclic_pair p 1 a
  have hn : ⟪ξ,ξ⟫_ℂ = 1 := by
    simpa only [map_one,ContinuousLinearMap.one_apply,h1] using hw 1
  have hp (A) (i k : Config A I) : ⟪ξ,π (j A (single i k 1)) ξ⟫_ℂ =
      if i = k then (blockWeight (rootMass ν) i : ℂ)^2 else 0 := by
    rw [hw,hj,rootMass_sq]
    exact site_word_state ν S b hb A i k
  obtain ⟨m,hm,ha,he⟩ := product_modular_model π _ hq s j hj ξ hd' (cyclic_dense p) hn hp
  have hU (g : (FreeGroup ι)) (a : T) : (U g).conjStarAlgEquiv (π a) = π (S.shift g a) :=
    (hu g a).trans (congrArg p.gnsStarAlgHom (Subtype.ext (hs g a)).symm)
  have hjU (g : (FreeGroup ι)) := product_conjugation_covariant (rootMass ν) s j hj π ξ m.J hd' (cyclic_dense p)
    (anti_continuous m.J m.anti) he (Equiv.mulLeft g) (S.shift g)
    (fun a i k => (S.shifted g a _).symm) (U g) (hf g) (hU g)
  have hV (g : (FreeGroup ι)) (a : p.GNS →L[ℂ] p.GNS) : a ∈ V ↔ (U g).conjStarAlgEquiv a ∈ V :=
    centralizer_covariant ξ N (U g) (hf g) (hN g) a
  let β := vnAction V U hV
  obtain ⟨P,hP,_,htP⟩ := spectral_expectation q (fun i => (hν i).ne') S b
  let ω := productFunctional ν (FreeGroup ι)
  have hω (a : T) : ⟪ξ,π a ξ⟫_ℂ = ω a := hw a
  have hs' := site_word_state ν S b hb
  obtain ⟨φ,hφ,hg⟩ := centralizer_generation S b ω q hs' P hP π ξ hω h1
    (cyclic_dense p) htP β U hU (fun _ _ => rfl)
  let f : (vnData V).carrier →⋆ₐ[ℂ] (vnData N).carrier :=
    V.toStarSubalgebra.subtype.codRestrict _ (fun a => ((stateCentralizer_iff N ξ _).mp a.property).1)
  have hlow := centralizer_abelian_lower ν ι hν S b hb φ β hg (by
    intro A i
    exact (hφ _).trans (congrArg π ((hP A i i).trans (if_pos rfl))))
  let γ := vnAction N U hN
  refine ⟨S,b,φ,β,hb,hg,hlow.1,le_antisymm ?_ hlow.2,?_,?_⟩
  case refine_2 =>
    intro g a
    change ⟪ξ,(U g).conjStarAlgEquiv a.val ξ⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ
    have hfix : (U g).symm ξ = ξ := (U g).symm_apply_eq.mpr (hf g).symm
    change ⟪ξ,U g (a.val ((U g).symm ξ))⟫_ℂ = _
    rw [hfix]
    exact (congrArg (fun z => ⟪z,U g (a.val ξ)⟫_ℂ) (hf g).symm).trans ((U g).inner_map_map _ _)
  case refine_3 =>
    have hg' : Generating (concretePredual N) S γ (shiftInclusion ν (FreeGroup ι)) := by
      refine matrix_product_generating (M := vnData N) (concretePredual N) S γ
        (shiftInclusion ν (FreeGroup ι)) π N.toStarSubalgebra.subtype ξ ?_ Subtype.val_injective
        (vn_normal N) (cyclic_dense p) (fun a => a.property) (fun _ => rfl) ω hω h1
        b (fun t => (ν.real {t} : ℂ)) hs'
      exact fun g x => Subtype.ext (hU g x).symm
    obtain ⟨r,u,hr,hunits,ht⟩ := full_chart_units S b (shiftInclusion ν (FreeGroup ι)) γ hg'.2.1
    obtain ⟨m',hξ,ha',hj',_,hp'⟩ := shift_joint_power ν hν S b hb u hunits
    have hi := vn_pair_covariance N U hN m' ha' (fun g => by rw [hξ]; exact hf g)
      (fun g => hj' g (U g) (hf g) (hU g))
    refine ⟨γ,m',⟨⟨f,fun _ _ h => Subtype.ext (congrArg (fun z : N.toStarSubalgebra => z.val) h),?_,
      fun _ _ => rfl,fun _ => rfl⟩⟩,hg',hξ,ha',vn_shift_values ν N m' γ S _ hg' ha' hi
        (matrix_shift_factor ν (FreeGroup ι)) r u hr ht hp'⟩
    intro x
    constructor
    · intro hx
      exact ⟨⟨x.val,(stateCentralizer_iff N ξ _).mpr
        ⟨x.property,fun y hy => hx ⟨y,hy⟩⟩⟩,rfl⟩
    · rintro ⟨a,rfl⟩ y
      exact ((stateCentralizer_iff N ξ _).mp a.property).2 y.val y.property
  letI : Nontrivial p.GNS := ⟨⟨ξ,0,fun h => by rw [h] at hn; simp at hn⟩⟩
  letI : Nontrivial (vnData V).carrier := ⟨⟨1,0,fun h => by
    have hz := congrArg (fun a : V.toStarSubalgebra => a.val ξ) h
    change (1 : p.GNS →L[ℂ] p.GNS) ξ = (0 : p.GNS →L[ℂ] p.GNS) ξ at hz
    simp at hz
    rw [hz] at hn
    simp at hn⟩⟩
  have hm' : ‖m.ξ‖ = 1 := by
    rw [hm]
    have hsq : ‖ξ‖^2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),hn]
      rfl
    nlinarith [norm_nonneg ξ]
  let ρ : (vnData V).carrier →⋆ₐ[ℂ] (p.GNS →L[ℂ] p.GNS) := V.toStarSubalgebra.subtype
  have htr : (fun a => vecForm m.ξ (ρ a)) = τ := by rw [hm]; rfl
  rw [← htr]
  have hinv := vn_pair_covariance N U hN m ha (fun g => by rw [hm]; exact hf g) hjU
  refine tensor_abelian_upper S b π w q (rootMass ν) (by simp [q])
    (fun i => Real.sqrt_pos.mpr (hν i)) m ha hm' (by rw [hm]; exact cyclic_dense p)
    β ρ (by rw [hm]; exact fun a => a.property) Subtype.val_injective
    (by rw [hm]; exact fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    (vnAction N U hN) f (fun _ _ => rfl) (fun _ => rfl) hinv ?_ hw' ?_ ?_
  · intro g x
    exact Subtype.ext (hU g x).symm
  · intro A X
    rw [hm]
    exact he A X
  · intro A i k
    rw [hm,hw,hw']
    exact hs' A i k

theorem simultaneous_shift_values (ι : Type) [DecidableEq ι] [Fintype ι] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra (FreeGroup ι) I
    let p := matrixProductState ν (FreeGroup ι)
    let ξ := cyclicVector p
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) ξ
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪ξ,a.val ξ⟫_ℂ
    let N := shiftClosure ν (FreeGroup ι)
    let ψ := fun x : N.toStarSubalgebra => ⟪ξ,x.val ξ⟫_ℂ
    ∃ (S : TensorSystem (FreeGroup ι) T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (φ : Channel T (vnData V)) (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) ∧ Generating (concretePredual V) S α φ ∧
      (∃ Q : OrbitPartition (κ := ι) α I,
        (∀ A i, (orbitWord α Q A i : V.toStarSubalgebra).val =
          p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) ∧
        generatesMASA α τ Q ∧ orbitRate α τ Q = (spectralSum q : EReal)) ∧
      abelianInvariant α τ = (spectralSum q : EReal) ∧
      ∃ (γ : FreeGroup ι →* (vnData N ≃⋆ₐ[ℂ] vnData N)) (m : ModularModel (vnData N) p.GNS),
        Nonempty (CentralizerAction γ ψ α τ) ∧
        Generating (concretePredual N) S γ (shiftInclusion ν (FreeGroup ι)) ∧
        m.ξ = ξ ∧ (∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x) ∧
        MatrixShiftValues ν N m γ := by
  obtain ⟨S,b,φ,β,hb,hg,hQ,hval,_,hrest⟩ := simultaneous_shift_values_invariant ν ι hν
  exact ⟨S,b,φ,β,hb,hg,hQ,hval,hrest⟩

theorem abelian_shift_value (ι : Type) [DecidableEq ι] [Fintype ι] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra (FreeGroup ι) I
    let p := matrixProductState ν (FreeGroup ι)
    let ξ := cyclicVector p
    let V := stateCentralizer (shiftClosure ν (FreeGroup ι)) ξ
    let q := fun i => ν.real {i}
    let τ := fun a : V.toStarSubalgebra => ⟪ξ,a.val ξ⟫_ℂ
    ∃ (S : TensorSystem (FreeGroup ι) T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
      (φ : Channel T (vnData V)) (α : (FreeGroup ι) →* (vnData V ≃⋆ₐ[ℂ] vnData V)),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra ((FreeGroup ι) → I)) waveSite).val =
        waveSite g x) ∧ Generating (concretePredual V) S α φ ∧
      (∃ Q : OrbitPartition (κ := ι) α I,
        (∀ A i, (orbitWord α Q A i : V.toStarSubalgebra).val =
          p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) ∧
        generatesMASA α τ Q ∧ orbitRate α τ Q = (spectralSum q : EReal)) ∧
      abelianInvariant α τ = (spectralSum q : EReal) := by
  obtain ⟨S,b,φ,β,hb,hg,hQ,hval,_⟩ := simultaneous_shift_values ν ι hν
  exact ⟨S,b,φ,β,hb,hg,hQ,hval⟩

end
end Entropy
