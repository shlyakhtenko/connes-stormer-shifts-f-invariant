import Entropy.Matrix.Events

namespace Entropy
open MeasureTheory MeasurableSpace Filter
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure FunctionModel (μ : Measure Ω) (s : ModularModel M H) where
  fn : M → Ω → ℂ
  integrable : ∀ x, Integrable (fn x) μ
  faithful : ∀ x y, fn x =ᵐ[μ] fn y → x = y
  zero : fn 0 =ᵐ[μ] (fun _ => 0)
  mul : ∀ x y, fn (x * y) =ᵐ[μ] (fun ω => fn x ω * fn y ω)
  state : ∀ x, vectorEval s s.ξ x = ∫ ω, fn x ω ∂μ
  right : ∀ x, s.J (s.act (star x) s.ξ) = s.act x s.ξ

variable {s : ModularModel M H} (r : FunctionModel μ s)
  {G K : Type} [DecidableEq G] [Fintype K] [DecidableEq K] (Y : G → Ω → K)
  (b : ∀ A : Finset G, LabelPartition (Config A K) M)
  (hb : ∀ A w, r.fn ((b A).atom w) =ᵐ[μ] (wordEvent Y A w).indicator (fun _ => 1))
  (hm : generateFrom (coordinateEvents Y) ≤ m)

include r in
theorem functions_commute (x y : M) : Commute x y := by
  apply r.faithful
  filter_upwards [r.mul x y,r.mul y x] with ω hx hy
  rw [hx,hy,mul_comm]

omit [DecidableEq G] [Fintype K] [DecidableEq K] in
include hm in
theorem word_measurable (A : Finset G) (w : Config A K) : MeasurableSet (wordEvent Y A w) := by
  rw [← words_generate] at hm
  exact hm _ (measurableSet_generateFrom ⟨A,w,rfl⟩)

include hb hm in
theorem word_integral (A : Finset G) (w : Config A K) (x : M) :
    vectorEval s s.ξ ((b A).atom w * x) = ∫ ω in wordEvent Y A w, r.fn x ω ∂μ := by
  rw [r.state,← integral_indicator (word_measurable Y hm A w)]
  apply integral_congr_ae
  filter_upwards [r.mul ((b A).atom w) x,hb A w] with ω h h'
  rw [h,h']
  by_cases ha : ω ∈ wordEvent Y A w <;> simp [ha]

include hb hm in
theorem word_probability (A : Finset G) (w : Config A K) :
    inner ℂ s.ξ (s.act ((b A).atom w) s.ξ) = (μ.real (wordEvent Y A w) : ℂ) := by
  change vectorEval s s.ξ _ = _
  rw [r.state,integral_congr_ae (hb A w),integral_indicator (word_measurable Y hm A w),
    setIntegral_const]
  simp

include hb in
theorem event_refinement (A B : Finset G) (h : A ⊆ B) (u : Config A K) (v : Config B K) :
    (b A).atom u * (b B).atom v = (b B).atom v ∨ (b A).atom u * (b B).atom v = 0 := by
  by_cases eq : u = restrictWord h v
  · left
    apply r.faithful
    filter_upwards [r.mul ((b A).atom u) ((b B).atom v),hb A u,hb B v] with ω hp hu hv
    rw [hp,hu,hv]
    by_cases hv' : ω ∈ wordEvent Y B v
    · have hu' : ω ∈ wordEvent Y A u := by
        rw [eq]
        exact fun i => hv' ⟨i,h i.property⟩
      simp [hu',hv']
    · simp [hv']
  · right
    apply r.faithful
    filter_upwards [r.mul ((b A).atom u) ((b B).atom v),hb A u,hb B v,r.zero] with ω hp hu hv hz
    rw [hp,hu,hv,hz]
    by_cases hv' : ω ∈ wordEvent Y B v
    · have hu' : ω ∉ wordEvent Y A u := fun ha =>
        eq (funext fun i => (ha i).symm.trans (hv' ⟨i,h i.property⟩))
      simp [hu']
    · simp [hv']

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) [Group G] {T : AlgebraData}

include hb hm in
theorem generating_from_words
    (hg : ∀ u : Set Ω, MeasurableSet u →
      ∃ v, MeasurableSet[generateFrom (coordinateEvents Y)] v ∧ u =ᵐ[μ] v)
    (S : TensorSystem G T) (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M)
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (t : ∀ A, Channel (sumAlgebra (fun _ : Config A K => Unit)) (S.block A).toAlgebraData)
    (ht : ∀ A y, restrictChannel S φ A (t A y) = labelHom (b A) y)
    (normal : ∀ x y : H, ∃ w : X, ∀ z : M, inner ℂ x (s.act z y) = e.symm z w) :
    Generating e S α φ := by
  apply partition_generating s e S α φ he b t ht normal (fun _ _ x => functions_commute r _ x)
    (event_refinement r Y b hb)
  intro x hx
  apply r.faithful
  refine EventuallyEq.trans ?_ r.zero.symm
  apply word_integrals_separate Y (by rwa [words_generate]) (by rw [← words_generate Y] at hg; exact hg)
    (r.integrable x)
  intro A w
  rw [← word_integral r Y b hb hm,hx]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty K]
local notation "D" => Finset (FreeGroup ι)

theorem bowen_value_in_model (Y' : FreeGroup ι → Ω → K)
    (a : ∀ A : D, LabelPartition (Config A K) M)
    (ha : ∀ A w, r.fn ((a A).atom w) =ᵐ[μ] (wordEvent Y' A w).indicator (fun _ => 1))
    (hy : generateFrom (coordinateEvents Y') ≤ m) :
    let h := fun A => matrixSiteEntropy (modularPair s) (labelChannel (a A))
    let c := fun A => sInf (sumTestValues (modularPair s) (labelChannel (a A)))
    leftRightValue h c h c = some (f (ι := ι)
      (fun A => spectralSum (fun w => μ.real (wordEvent Y' A w)))) :=
  partition_value s a _ (word_probability r Y' a ha hy) (fun _ _ => r.right _)

end
end Entropy
