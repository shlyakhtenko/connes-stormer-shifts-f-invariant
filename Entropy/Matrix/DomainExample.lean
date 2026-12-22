import Entropy.Matrix.DomainScalar
namespace Entropy
open MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type} [DecidableEq ι] [Fintype ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset G

theorem domain_f_not_top (a : D → ℝ) : f a ≠ ⊤ := by
  have h := iInf_le (fun A : {A : D // Rooted A} => (F shift a A.val : EReal))
    ⟨_,ball_rooted 0⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h

theorem domain_first_bot (h c : D → ℝ) (he : channelValue h c = some ⊥) : f h = ⊥ := by
  unfold channelValue at he
  split at he
  · have hh := Option.some.inj he
    rw [sub_eq_add_neg,EReal.add_eq_bot_iff,EReal.neg_eq_bot_iff] at hh
    exact hh.resolve_right (domain_f_not_top c)
  contradiction

variable {M Z : AlgebraData} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (s : ModularModel M H) (q : VectorPairing Z K)
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (d : StrongDual ℂ Y ≃ₗᵢ[ℂ] Z)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (β : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z))

def domainUndefined : Prop :=
  ∃ (T : AlgebraData) (S : TensorSystem G T) (φ : Channel T Z)
    (δ : D → Type) (_ : ∀ A, Fintype (δ A)) (_ : ∀ A, DecidableEq (δ A))
    (_ : ∀ A, Nonempty (δ A)) (_ : Subsingleton (δ ∅))
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (δ A))
    (u : ChannelFamily Z δ), Generating d S β φ ∧
      (∀ A, u.ch A = projectedRestriction S r φ A) ∧
      (∀ g, Translates u (Equiv.mulLeft g) (β g)) ∧
      channelValue (fun A => matrixSiteEntropy q (u.ch A))
        (fun A => sInf (matrixTestValues q (u.ch A))) = none

omit [CompleteSpace X] in
theorem domain_transfer (hz : ∀ z : Z, ∃ c : ℂ, z = c • (1 : Z))
    (hp : ∀ g a b, (modularPair s).form (α g a) (α g b) = (modularPair s).form a b)
    (hr : realizesValue (modularPair s) e α ⊥) : domainUndefined (ι := ι) q d β := by
  obtain ⟨T,S,φ,δ,fd,dd,nd,sd,r,u,hg,hu,ht,hv⟩ := hr
  let w := domainAverage s Z
  have hw (g : G) (x : M) : w (α g x) = β g (w x) := by
    have h := hp g x 1
    rw [map_one] at h
    unfold w
    rw [domain_average_apply,domain_average_apply,h,map_smul,map_one (β g)]
  let v : ChannelFamily Z δ := {
    ch := fun A => w.comp (u.ch A)
    split := u.split
    assoc := u.assoc
    left := by
      intro A B C h e' i j
      have hh := congrArg w (u.left h e' i j)
      rw [map_sum] at hh
      exact hh
    right := by
      intro A B C h e' i j
      have hh := congrArg w (u.right h e' i j)
      rw [map_sum] at hh
      exact hh }
  refine ⟨T,S,w.comp φ,δ,fd,dd,nd,sd,r,v,domain_scalar_generating q hz d β S _ ?_,?_,?_,?_⟩
  · intro g x
    rw [channel_comp_apply,hg.2.1,hw]; rfl
  · intro A
    change w.comp (u.ch A) = _
    rw [hu]; apply channel_ext; intro x; rfl
  · intro g A
    obtain ⟨j,hj⟩ := ht g A
    refine ⟨j,fun a b => ?_⟩
    exact (congrArg w (hj a b)).trans (hw g _)
  apply (channel_undefined _ _).mpr
  simp only [domain_scalar_tests q hz,v,w,domain_marginal]
  exact ⟨domain_first_bot _ _ hv,domain_first_bot _ _ hv⟩

attribute [local instance] labelShift

theorem domain_scalar_example (i : ι) (hr : 1 < Fintype.card ι) :
    let μ := labelMeasure pointLaw ι
    let γ := inducedAction (label_preserving (ι := ι) pointLaw)
    realizesValue (probabilityPair μ) (functionPredual μ) γ 0 ∧
    domainUndefined (ι := ι) (probabilityPair μ) (functionPredual μ) γ := by
  intro μ γ
  constructor
  · have h := point_value ι
    unfold actionValue at h
    split at h
    · rename_i he
      have hz : he.choose = 0 := by simpa using Option.some.inj h
      rw [← hz]
      exact he.choose_spec
    contradiction
  letI := domainAction i
  let p := fun x : Multiplicative ℤ → Bool => x 1
  have hp (k : Bool) : MeasurableSet {x | p x = k} :=
    (show Measurable p by unfold p; fun_prop) (measurableSet_singleton k)
  have h := bowen_all_channels (domain_preserves i) p hp (domain_generates i)
  have he := Option.some.inj (h.1.symm.trans (domain_partition i hr))
  exact domain_transfer (multiplicationModel (boundedFunctions domainLaw)) (probabilityPair μ)
    (functionPredual domainLaw) (functionPredual μ) (inducedAction (domain_preserves i)) γ
    (singleton_scalars μ) (probability_invariant (domain_preserves i)) ((h.2 ⊥).mpr he.symm)
end
end Entropy
