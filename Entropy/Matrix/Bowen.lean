import Entropy.Matrix.Realize

namespace Entropy
open MeasureTheory MeasurableSpace
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {M T : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : ModularModel M H} (r : FunctionModel μ s)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
  {ι K : Type} [DecidableEq ι] [Fintype ι] [Fintype K] [DecidableEq K] [Nonempty K]
local notation "D" => Finset (FreeGroup ι)

theorem bowen_partition (hr : HasIndicators r)
    (normal : ∀ x y : H, ∃ w : X, ∀ z : M, inner ℂ x (s.act z y) = e.symm z w)
    (S : TensorSystem (FreeGroup ι) T)
    (a : LabelPartition K S.base.toAlgebraData)
    (hs : Function.Surjective (labelChannel a))
    (hd : Fintype.card (PairsOf (id : K → K)) = Module.finrank ℂ S.base)
    (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (Y : FreeGroup ι → Ω → K)
    (hm : generateFrom (coordinateEvents Y) ≤ m)
    (hg : ∀ u : Set Ω, MeasurableSet u →
      ∃ v, MeasurableSet[generateFrom (coordinateEvents Y)] v ∧ u =ᵐ[μ] v)
    (ha : ∀ g h i x, r.fn x =ᵐ[μ] {z | Y h z = i}.indicator (fun _ => 1) →
      r.fn (α g x) =ᵐ[μ] {z | Y (g * h) z = i}.indicator (fun _ => 1)) :
    ∃ (φ : Channel T M)
      (q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A K)),
      Generating e S α φ ∧
      (∀ A i j, S.incl A ((q A).project (Matrix.single i j 1)) =
        tensorWord (localUnits S.site S.commute (labelChannel a)) i j) ∧
      (∀ g i, r.fn (φ (S.site g (a.atom i))) =ᵐ[μ] {z | Y g z = i}.indicator (fun _ => 1)) ∧
      (let h := fun A => matrixSiteEntropy (modularPair s) (projectedRestriction S q φ A)
       let c := fun A => sInf (sumTestValues (modularPair s) (projectedRestriction S q φ A))
       leftRightValue h c h c = some (f (ι := ι)
         (fun A => spectralSum (fun w => μ.real (wordEvent Y A w))))) := by
  choose b hb using realize_words r hr Y hm
  choose P _ hP using fun g i => hr.indicator {z | Y g z = i}
    (hm _ (measurableSet_generateFrom ⟨g,i,rfl⟩))
  have ha' (g h i) : P (g * h) i = α g (P h i) :=
    r.faithful _ _ ((hP _ _).trans (ha g h i _ (hP h i)).symm)
  obtain ⟨φ,q,hv,hq,hφ⟩ := partition_extension S a hs hd b P
    (fun A g h i w => indicator_action r Y A g h i w _ _ (hP g i) (hb A w))
  let u : Channel T M := homChannel φ
  have he : ∀ g x, u (S.shift g x) = α g (u x) :=
    partition_equivariant S a hs P α φ hφ ha'
  have eq (A : D) : projectedRestriction S q u A = labelChannel (b A) := by
    apply channel_ext
    exact hq A
  refine ⟨u,q,?_,hv,?_,?_⟩
  · apply generating_from_words r Y b hb hm e hg S α u he
      (fun A => (q A).project.comp (homChannel (scalarEmbed _))) _ normal
    intro A y
    exact (hq A _).trans (label_embed (b A) y)
  · intro g i
    change r.fn (φ _) =ᵐ[μ] _
    rw [hφ]
    exact hP g i
  · simp only [eq]
    exact bowen_value_in_model r Y b hb hm

end
end Entropy
