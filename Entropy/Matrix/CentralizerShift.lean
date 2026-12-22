import Entropy.Matrix.CentralCopy
import Entropy.Matrix.PinchedModel
import Entropy.Matrix.CentralizerTests
import Entropy.Matrix.ShiftChart
import Entropy.Matrix.ProductAction

namespace Entropy
open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]


def implementsProductShift (G : Type) [Group G] [DecidableEq G]
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS)) :=
  let p := matrixProductState ν G
  let β := innerAction (T := waveAlgebra (G → I)) waveSite (waveAction G I) wave_covariant
  (∀ g, U g (cyclicVector p) = cyclicVector p) ∧
    (∀ g a, (U g).conjStarAlgEquiv (p.gnsStarAlgHom a) = p.gnsStarAlgHom (β g a)) ∧
    ∀ g a, a ∈ shiftClosure ν G ↔ (U g).conjStarAlgEquiv a ∈ shiftClosure ν G

theorem implemented_shift_data (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i})
    (U : G →* ((matrixProductState ν G).GNS ≃ₗᵢ[ℂ] (matrixProductState ν G).GNS))
    (him : implementsProductShift ν G U) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let q := fun i => ν.real {i}
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (P : Channel T T),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ A (i k : Config A I), P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if blockWeight q i = blockWeight q k then
          tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0) ∧
      ∃ (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
        (m : ModularModel (vnData V) p.GNS),
        (∀ g (a : V.toStarSubalgebra), (α g a : V.toStarSubalgebra).val =
          (U g).conjStarAlgEquiv a.val) ∧
        (∀ x, (φ x : V.toStarSubalgebra).val = p.gnsStarAlgHom (P x)) ∧
        Generating (concretePredual V) S α φ ∧ m.ξ = cyclicVector p ∧
        (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) ∧
        (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
        (∀ a b : V.toStarSubalgebra, (modularPair m).form a b =
          ⟪cyclicVector p,a.val (b.val (cyclicVector p))⟫_ℂ) ∧
        ∃ (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
          (v : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
          (∀ A, v.ch A = projectedRestriction S r φ A) ∧
          (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
          (∀ A i k, v.ch A (single i k 1) =
            φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) ∧
          ∀ A, let D := jointDensity (modularPair m) (v.ch A) (v.ch A)
            vonEntropy (marginalA D) = size A * spectralSum q ∧
            vonEntropy D = eigenEntropy q A ∧
            sInf (matrixTestValues (modularPair m) (v.ch A)) =
              -size A * spectralSum q + eigenEntropy q A := by
  intro T p V q
  let N := shiftClosure ν G
  obtain ⟨S,⟨b,hb⟩,hs⟩ := infinite_matrix_shift G I
  obtain ⟨hf,hu,hN⟩ := him
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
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
  have ht (A B) (h : A ⊆ B) : (j A).range ≤ (j B).range := by
    rw [hr,hr]
    exact block_inclusion S h
  have hd' : Dense (⋃ A, Set.range (j A)) := by
    change Dense (⋃ A, ((j A).range : Set T))
    simp_rw [hr]
    exact S.dense
  let ξ := cyclicVector p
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
  have hU (g : G) (a : T) : (U g).conjStarAlgEquiv (π a) = π (S.shift g a) :=
    (hu g a).trans (congrArg p.gnsStarAlgHom (Subtype.ext (hs g a)).symm)
  have hjU (g : G) := product_conjugation_covariant (rootMass ν) s j hj π ξ m.J hd' (cyclic_dense p)
    (anti_continuous m.J m.anti) he (Equiv.mulLeft g) (S.shift g)
    (fun a i k => (S.shifted g a _).symm) (U g) (hf g) (hU g)
  have hV (g : G) (a : p.GNS →L[ℂ] p.GNS) : a ∈ V ↔ (U g).conjStarAlgEquiv a ∈ V :=
    centralizer_covariant ξ N (U g) (hf g) (hN g) a
  let β := vnAction V U hV
  obtain ⟨P,hP,_,htP⟩ := spectral_expectation q (fun i => (hν i).ne') S b
  let ω := productFunctional ν G
  have hω (a : T) : ⟪ξ,π a ξ⟫_ℂ = ω a := hw a
  have hs' := site_word_state ν S b hb
  obtain ⟨φ,hφ,hg⟩ := centralizer_generation S b ω q hs' P hP π ξ hω h1
    (cyclic_dense p) htP β U hU (fun _ _ => rfl)
  let f : (vnData V).carrier →⋆ₐ[ℂ] (vnData N).carrier :=
    V.toStarSubalgebra.subtype.codRestrict _ (fun a => ((stateCentralizer_iff N ξ _).mp a.property).1)
  let m' := restrictModular (A := vnData V) f m
  have ha' (a : V.toStarSubalgebra) x : m'.act a x = a.val x := ha (f a) x
  have hi := vn_pair_covariance V U hV m' ha' (fun g => by change U g m.ξ = m.ξ; rw [hm]; exact hf g) hjU
  obtain ⟨r,v,hr,hv,ht'⟩ := full_chart_units S b φ β hg.2.1
  have htrace (a b : V.toStarSubalgebra) :
      (modularPair m').form a b = ⟪ξ,a.val (b.val ξ)⟫_ℂ := by
    have hc := central_copy π (rootMass ν) (fun i => Real.sqrt_pos.mpr (hν i)) j m ha
      (fun A X => by rw [hm]; exact he A X) hd' (by rw [hm]; exact cyclic_dense p)
      b.val (by rw [hm]; exact b.property)
    rw [mirror_apply,m.fixed] at hc
    rw [modular_formula]
    erw [ha',ha']
    change ⟪m.ξ,a.val (m.J (star b.val m.ξ))⟫_ℂ = _
    rw [hc,hm]
  refine ⟨S,b,P,hb,hP,φ,β,m',fun _ _ => rfl,hφ,hg,hm,ha',hi,htrace,r,v,hr,ht',hv,?_⟩
  intro A
  have hξ : m'.ξ = ξ := hm
  have hc (a : V.toStarSubalgebra) := (stateCentralizer_iff N ξ _).mp a.property
  refine centralizer_test_values ν A m' π V.toStarSubalgebra.subtype (j A) (v.ch A) hν ha'
    (fun X => by rw [hξ]; exact he A X) ω (fun x => by rw [hξ]; exact hw x) h1
    (fun a => (hc a).1) (fun a x => by rw [hξ]; exact (hc a).2 _ (normalInclusion π x).property)
    (by simp) (fun i k => by rw [hj]; exact hs' A i k)
    (separated_dense s j hj ω (fun t => (q t : ℂ)) ht hd' hs' A) ?_
  intro X
  induction X using Matrix.induction_on' with
  | h_zero => rw [map_zero,map_zero,map_zero,map_zero,map_zero]
  | h_add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,hx,hy]
  | h_std_basis i k t =>
    have hz : single i k t = t • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,map_smul,map_smul,pinch_single]
    erw [hv A i k]
    have hval (a : T) : V.toStarSubalgebra.subtype (φ a) = π (P a) := hφ a
    erw [hval,hP]
    simp only [eigen_label_eq]
    split
    · exact congrArg (fun a => t • π a) (hj A i k).symm
    · exact congrArg (fun a => t • π a) (map_zero (j A)).symm

theorem centralizer_shift_data (G : Type) [Group G] [DecidableEq G] (hν : ∀ i, 0 < ν.real {i}) :
    let T := infiniteMatrixAlgebra G I
    let p := matrixProductState ν G
    let V := stateCentralizer (shiftClosure ν G) (cyclicVector p)
    let q := fun i => ν.real {i}
    ∃ (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (P : Channel T T),
      (∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveSite g x) ∧
      (∀ A (i k : Config A I), P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if blockWeight q i = blockWeight q k then
          tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0) ∧
      ∃ (φ : Channel T (vnData V)) (α : G →* (vnData V ≃⋆ₐ[ℂ] vnData V))
        (m : ModularModel (vnData V) p.GNS),
        (∀ x, (φ x : V.toStarSubalgebra).val = p.gnsStarAlgHom (P x)) ∧
        Generating (concretePredual V) S α φ ∧ m.ξ = cyclicVector p ∧
        (∀ (a : V.toStarSubalgebra) x, m.act a x = a.val x) ∧
        (∀ g a b, (modularPair m).form (α g a) (α g b) = (modularPair m).form a b) ∧
        (∀ a b : V.toStarSubalgebra, (modularPair m).form a b =
          ⟪cyclicVector p,a.val (b.val (cyclicVector p))⟫_ℂ) ∧
        ∃ (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
          (v : ChannelFamily (vnData V) (fun A : Finset G => Config A I)),
          (∀ A, v.ch A = projectedRestriction S r φ A) ∧
          (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧
          (∀ A i k, v.ch A (single i k 1) =
            φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) ∧
          ∀ A, let D := jointDensity (modularPair m) (v.ch A) (v.ch A)
            vonEntropy (marginalA D) = size A * spectralSum q ∧
            vonEntropy D = eigenEntropy q A ∧
            sInf (matrixTestValues (modularPair m) (v.ch A)) =
              -size A * spectralSum q + eigenEntropy q A := by
  obtain ⟨U,h⟩ := matrix_product_normal_shift ν G
  obtain ⟨S,b,P,hb,hP,φ,α,m,_,k⟩ := implemented_shift_data ν G hν U h
  exact ⟨S,b,P,hb,hP,φ,α,m,k⟩

end
end Entropy
