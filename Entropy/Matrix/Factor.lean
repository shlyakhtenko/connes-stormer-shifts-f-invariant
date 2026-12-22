import Entropy.Matrix.FullShift

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {T : AlgebraData} {I H : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (j : Matrix I I ℂ →⋆ₐ[ℂ] T)
  (ω : T →L[ℂ] ℂ) (q : I → ℂ)

theorem central_column (a : H →L[ℂ] H) (ha : ∀ x, Commute a (π x)) (o i l : I) :
    ⟪columnVector π j o ξ i,a (columnVector π j o ξ l)⟫_ℂ =
      if i = l then ⟪ξ,π (j (single o o 1)) (a ξ)⟫_ℂ else 0 := by
  unfold columnVector
  rw [← ContinuousLinearMap.mul_apply,(ha _).eq,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
    ← ContinuousLinearMap.mul_apply,← map_mul,← map_mul]
  by_cases h : i = l
  · subst l; rw [single_mul_single_same,one_mul,if_pos rfl]
  · rw [single_mul_single_of_ne (1 : ℂ) o i l h,map_zero,map_zero,if_neg h]
    simp

theorem central_compression
    (hw : ∀ b, ⟪ξ,π b ξ⟫_ℂ = ω b)
    (hp : ∀ i k, ω (j (single i k 1)) = if i = k then q i else 0)
    (hu : ω 1 = 1) (hd : Dense (Submodule.span ℂ (separatedWords j ω q) : Set T))
    (a : H →L[ℂ] H) (ha : a ∈ normalClosure π) (hc : ∀ x, Commute a (π x))
    (Y Z : Matrix I I ℂ) :
    ⟪π (j Y) ξ,a (π (j Z) ξ)⟫_ℂ =
      ⟪π (j Y) ξ,(⟪ξ,a ξ⟫_ℂ • (1 : H →L[ℂ] H)) (π (j Z) ξ)⟫_ℂ := by
  obtain ⟨o,c,hc'⟩ := column_choice π ξ j ω q hw hp hu
  let v := columnVector π j o (c • ξ)
  obtain ⟨_,h,hr⟩ := normalized_column π ξ j ω q hw hp hd o c hc'
  let z := ⟪c • ξ,π (j (single o o 1)) (a (c • ξ))⟫_ℂ
  have hm (i l : I) : (z • (1 : Matrix I I ℂ)) i l = ⟪v i,a (v l)⟫_ℂ := by
    unfold v
    rw [central_column π _ j a hc]
    simp [Matrix.one_apply,z,mul_assoc]
  have he := word_compression_fixed π j ξ v q h hr a ha _ hm
  simp only [map_smul,map_one,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
    inner_smul_right] at he
  have ht := he 1 1
  have hn : ⟪ξ,ξ⟫_ℂ = 1 := by simpa using (hw 1).trans hu
  simp only [map_one,ContinuousLinearMap.one_apply,hn,mul_one] at ht
  rw [← he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right,ht]

variable {G : Type} [Group G] [DecidableEq G] [Nonempty I] [Nontrivial T]
  (S : TensorSystem G T)

theorem full_product_factor
    (hd : DenseRange (fun x => π x ξ))
    (hw : ∀ a, ⟪ξ,π a ξ⟫_ℂ = ω a) (hu : ω 1 = 1)
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass q i else 0)
    (a : H →L[ℂ] H) (ha : a ∈ normalClosure π) (hc : ∀ x, Commute a (π x)) :
    a = ⟪ξ,a ξ⟫_ℂ • (1 : H →L[ℂ] H) := by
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
  have hx (A) := separated_dense s j hj ω q ht hd' hp A

  let L := ⟪ξ,a ξ⟫_ℂ • (1 : H →L[ℂ] H)
  have hπ : Continuous π := by fun_prop
  have he : ∀ x y : H, ⟪x,a y⟫_ℂ = ⟪x,L y⟫_ℂ := by
    refine hd.induction_on₂ (p := fun x y => ⟪x,a y⟫_ℂ = ⟪x,L y⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    refine hd'.denseRange_val.induction_on₂
      (p := fun x y => ⟪π x ξ,a (π y ξ)⟫_ℂ = ⟪π x ξ,L (π y ξ)⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨x,hx'⟩ ⟨y,hy'⟩
    obtain ⟨A,hA⟩ := Set.mem_iUnion.mp hx'
    obtain ⟨B,hB⟩ := Set.mem_iUnion.mp hy'
    obtain ⟨Y,hY⟩ := ht A (A ∪ B) Finset.subset_union_left hA
    obtain ⟨Z,hZ⟩ := ht B (A ∪ B) Finset.subset_union_right hB
    change j (A ∪ B) Y = x at hY
    change j (A ∪ B) Z = y at hZ
    dsimp only
    rw [← hY,← hZ]
    exact central_compression π ξ (j _) ω (configMass q) hw
      (fun i k => by rw [hj,hp]) hu (hx _) a ha hc Y Z
  apply ContinuousLinearMap.ext
  intro y
  exact ext_inner_left ℂ (fun x => he x y)

open MeasureTheory
variable [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem matrix_shift_factor (G : Type) [Group G] [DecidableEq G]
    (a : vnData (shiftClosure ν G))
    (hc : ∀ y : vnData (shiftClosure ν G), Commute a y) :
    ∃ z : ℂ, a = z • (1 : vnData (shiftClosure ν G)) := by
  obtain ⟨S,⟨b,hb⟩,_⟩ := infinite_matrix_shift G I
  obtain ⟨ξ,_,hd,hw⟩ := matrix_product_cyclic ν G
  let p := matrixProductState ν G
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  let x : (shiftClosure ν G).toStarSubalgebra := a
  refine ⟨⟪ξ,x.val ξ⟫_ℂ,?_⟩
  apply Subtype.ext
  exact full_product_factor (T := infiniteMatrixAlgebra G I) p.gnsStarAlgHom ξ
    (productFunctional ν G) (fun i => (ν.real {i} : ℂ)) S hd hw h1 b
    (site_word_state ν S b hb) x.val x.property
    (fun y => congrArg (fun u : (shiftClosure ν G).toStarSubalgebra => u.val)
      (hc (shiftInclusion ν G y)).eq)

end
end Entropy
