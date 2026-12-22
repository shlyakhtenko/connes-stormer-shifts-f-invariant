import Entropy.Matrix.Bowen

namespace Entropy
open Matrix Finset
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {B : AlgebraData}
  (j : (K → ℂ) ≃⋆ₐ[ℂ] B)

def pointLabels : LabelPartition K B where
  atom i := j (fun k => if i = k then 1 else 0)
  total := by
    rw [← map_sum,← map_one j]
    apply congrArg j
    funext k
    simp [Finset.sum_apply]
  ortho := by
    intro i l
    rw [← map_mul]
    by_cases h : i = l
    · subst l
      rw [if_pos rfl]
      apply congrArg j
      funext k
      simp
    · rw [if_neg h,← map_zero j]
      apply congrArg j
      funext k
      by_cases hk : i = k
      · subst k
        simp [Ne.symm h]
      · simp [hk]
  adj := by
    intro i
    rw [← map_star]
    apply congrArg j
    funext k
    simp [apply_ite]

theorem pointLabels_onto : Function.Surjective (labelChannel (pointLabels j)) := by
  intro b
  obtain ⟨x,rfl⟩ := j.surjective b
  refine ⟨diagonal x,?_⟩
  rw [label_apply]
  change (∑ i, (diagonal x) i i • j (fun k => if i = k then 1 else 0)) = _
  simp_rw [diagonal_apply_eq,← map_smul]
  rw [← map_sum]
  apply congrArg j
  funext k
  simp [Finset.sum_apply]

include j in
theorem pointLabels_dimension :
    Fintype.card (PairsOf (id : K → K)) = Module.finrank ℂ B := by
  let e : K ≃ PairsOf (id : K → K) :=
    { toFun := fun i => ⟨(i,i),rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i,l⟩,h⟩
        change i = l at h
        subst l
        rfl }
  rw [← Fintype.card_congr e,← j.toAlgEquiv.toLinearEquiv.finrank_eq]
  simp

open MeasureTheory MeasurableSpace
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {M T : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : ModularModel M H} (r : FunctionModel μ s)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
  {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty K] [MulAction (FreeGroup ι) Ω]
local notation "D" => Finset (FreeGroup ι)

def itinerary (p : Ω → K) (g : FreeGroup ι) (x : Ω) := p (g⁻¹ • x)

theorem bowen_action [IsProbabilityMeasure μ] (hr : HasIndicators r)
    (normal : ∀ x y : H, ∃ w : X, ∀ z : M, inner ℂ x (s.act z y) = e.symm z w)
    (S : TensorSystem (FreeGroup ι) T)
    (j₀ : (K → ℂ) ≃⋆ₐ[ℂ] S.base)
    (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
    (mp : ∀ g : FreeGroup ι, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (impl : ∀ g x, r.fn (α g x) =ᵐ[μ] fun z => r.fn x (g⁻¹ • z))
    (p : Ω → K) (hp : ∀ i, MeasurableSet {x | p x = i})
    (hg : ∀ u : Set Ω, MeasurableSet u →
      ∃ v, MeasurableSet[generateFrom (coordinateEvents (itinerary (ι := ι) p))] v ∧ u =ᵐ[μ] v) :
    ∃ (φ : Channel T M)
      (q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A K)),
      Generating e S α φ ∧
      (∀ A i j, S.incl A ((q A).project (Matrix.single i j 1)) =
        tensorWord (localUnits S.site S.commute (labelChannel (pointLabels (B := S.base.toAlgebraData) j₀))) i j) ∧
      (∀ g i, r.fn (φ (S.site g ((pointLabels (B := S.base.toAlgebraData) j₀).atom i))) =ᵐ[μ] {z | itinerary p g z = i}.indicator (fun _ => 1)) ∧
      (let h := fun A => matrixSiteEntropy (modularPair s) (projectedRestriction S q φ A)
       let c := fun A => sInf (sumTestValues (modularPair s) (projectedRestriction S q φ A))
       leftRightValue h c h c = some (f (ι := ι)
         (fun A => spectralSum (fun w => μ.real (wordEvent (itinerary (ι := ι) p) A w))))) := by
  let Y := itinerary (ι := ι) p
  have hm : generateFrom (coordinateEvents Y) ≤ m := by
    apply generateFrom_le
    rintro _ ⟨g,i,rfl⟩
    exact (mp g⁻¹).measurable (hp i)
  exact bowen_partition r e hr normal S (pointLabels j₀) (pointLabels_onto j₀)
    (pointLabels_dimension j₀) α Y hm hg (by
      intro g h i x hx
      refine (impl g x).trans ?_
      have eq := (mp g⁻¹).quasiMeasurePreserving.ae_eq_comp hx
      filter_upwards [eq] with z hz
      simpa [Y,itinerary,Function.comp_def,mul_smul] using hz)

end
end Entropy
