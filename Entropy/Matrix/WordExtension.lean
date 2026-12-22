import Entropy.Matrix.TensorChannelExtension
import Entropy.Matrix.WeightedInclusion
import Entropy.Matrix.FullCoordinates

namespace Entropy
open Matrix Finset
noncomputable section
variable {I G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T M : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  (u : ∀ A : Finset G, Channel (fullMatrix (Config A I)) M)

theorem word_channel_extension
    (hu : ∀ {A B C : Finset G} (h : Disjoint A B) (e : A ∪ B = C) (i k : Config A I),
      ∑ t : Config B I, u C (single (mergeConfig h e (i,t)) (mergeConfig h e (k,t)) 1) =
        u A (single i k 1)) :
    ∃ φ : Channel T M, ∀ A (i k : Config A I),
      φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        u A (single i k 1) := by
  choose w hw using full_block_equiv S b
  let j := fun A => (S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A))
  let s := localUnits S.site S.commute (baseHom S b)
  have hj (A) (i k : Config A I) : j A (single i k 1) = tensorWord s i k := hw A i k
  let v := fun A => (u A).comp
    (homChannel (A := (S.block A).toAlgebraData) (B := fullMatrix (Config A I)) (w A).symm)
  have hv (A X) : v A (w A X) = u A X := by
    change u A ((w A).symm (w A X)) = _
    rw [StarAlgEquiv.symm_apply_apply]
  have hc (A C : Finset G) (hac : A ⊆ C) (x : S.block A) :
      v C (includeBlock S hac x) = v A x := by
    let B := C \ A
    have h : Disjoint A B := disjoint_sdiff
    have e : A ∪ B = C := union_sdiff_of_subset hac
    have hs (i k : Config A I) : v C (includeBlock S hac (w A (single i k 1))) =
        u A (single i k 1) := by
      let Y := ∑ t : Config B I, single (mergeConfig h e (i,t)) (mergeConfig h e (k,t)) (1 : ℂ)
      have hy : includeBlock S hac (w A (single i k 1)) = w C Y := by
        apply S.embeds C
        rw [includeBlock_apply]
        exact (enlarge_single s j hj h e i k 1).symm
      rw [hy,hv]
      unfold Y
      rw [map_sum,hu h e]
    obtain ⟨X,rfl⟩ := (w A).surjective x
    change v C (includeBlock S hac (w A X)) = v A (w A X)
    rw [hv]
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => simp only [map_add,hx,hy]
    | h_std_basis i k z =>
      have hz : single i k z = z • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [hz,map_smul,map_smul,map_smul,map_smul,hs]
  obtain ⟨φ,hφ⟩ := tensor_channel_extension S v hc
  refine ⟨φ,fun A i k => ?_⟩
  rw [← hw,hφ,hv]

end
end Entropy
