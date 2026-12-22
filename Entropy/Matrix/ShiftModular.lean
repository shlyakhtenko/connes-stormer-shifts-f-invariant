import Entropy.Matrix.ShiftCovariance
import Entropy.Matrix.FullShift

namespace Entropy
open MeasureTheory Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
variable {G I : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSpace I] [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

def rootMass (i : I) := Real.sqrt (ν.real {i})

omit [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  [MeasurableSingletonClass I] [IsProbabilityMeasure ν] in
theorem rootMass_sq {A : Finset G} (i : Config A I) :
    (blockWeight (rootMass ν) i : ℂ)^2 = configMass (fun t => (ν.real {t} : ℂ)) i := by
  rw [← Complex.ofReal_pow,blockWeight,← Finset.prod_pow,Complex.ofReal_prod]
  unfold configMass
  apply Finset.prod_congr rfl
  intro g _
  rw [rootMass,Real.sq_sqrt measureReal_nonneg]

theorem matrix_shift_modular (hν : ∀ i, 0 < ν.real {i})
    (S : TensorSystem G (infiniteMatrixAlgebra G I))
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (hb : ∀ g x, (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
      waveSite g x) :
    let p := matrixProductState ν G
    let s := localUnits S.site S.commute (baseHom S b)
    ∃ m : ModularModel (vnData (shiftClosure ν G)) p.GNS,
      m.ξ = cyclicVector p ∧
      (∀ (a : (shiftClosure ν G).toStarSubalgebra) x, m.act a x = a.val x) ∧
      (∀ (g : G) (U : p.GNS ≃ₗᵢ[ℂ] p.GNS), U (cyclicVector p) = cyclicVector p →
        (∀ a, U.conjStarAlgEquiv (p.gnsStarAlgHom a) = p.gnsStarAlgHom (S.shift g a)) →
        ∀ x, U (m.J x) = m.J (U x)) ∧
      (∀ A (i k : Config A I), ∃ c : ℝ, 0 < c ∧
        let x := p.gnsStarAlgHom (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)
        m.J (star x m.ξ) = (c : ℂ) • x m.ξ) ∧
      ∀ A (i r k l : Config A I),
        (modularPair m).form (shiftInclusion ν G (tensorWord s k i))
          (shiftInclusion ν G (tensorWord s r l)) =
        if i = r ∧ k = l then
          (blockWeight (rootMass ν) i : ℂ) * blockWeight (rootMass ν) k else 0 := by
  intro p s
  let T := infiniteMatrixAlgebra G I
  have h1 : p 1 = 1 := productFunctional_one ν G
  letI : Nontrivial (infiniteMatrixAlgebra G I).carrier := ⟨⟨1,0,fun h => by
    have e := congrArg p h
    rw [h1,map_zero] at e
    exact one_ne_zero e⟩⟩
  choose w hw' using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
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
  refine ⟨m,hm,ha,?_,?_,?_⟩
  · intro g U hf hu
    exact product_conjugation_covariant (rootMass ν) s j hj π ξ m.J hd' (cyclic_dense p)
      (anti_continuous m.J m.anti) he (Equiv.mulLeft g) (S.shift g)
      (fun a i k => (S.shifted g a _).symm) U hf hu
  · intro A i k
    have hpos (z : Config A I) : 0 < blockWeight (rootMass ν) z :=
      Finset.prod_pos fun g _ => Real.sqrt_pos.mpr (hν (z g))
    refine ⟨_,div_pos (hpos i) (hpos k),?_⟩
    change m.J (star (π (tensorWord s i k)) m.ξ) = _ • π (tensorWord s i k) m.ξ
    rw [← hj,hm,← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
      he,weightedStar_single,map_one,mul_one,map_smul,map_smul,ContinuousLinearMap.smul_apply,
      Complex.ofReal_div]
  intro A i r k l
  rw [← hj,← hj]
  exact product_modular_units π _ hq j ξ m hm ha he hp A i r k l

end
end Entropy
