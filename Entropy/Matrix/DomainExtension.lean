import Entropy.Matrix.TensorPinching
import Entropy.Matrix.DomainRates
import Mathlib.LinearAlgebra.Matrix.Reindex
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def domainReindex (e : I ≃ J) : Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ where
  __ := reindexAlgEquiv ℂ ℂ e
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem domain_reindex_single (e : I ≃ J) (i j : I) :
    domainReindex e (single i j 1) = single (e i) (e j) 1 := by
  ext k l
  change single i j (1 : ℂ) (e.symm k) (e.symm l) = _
  simp [single_apply,Equiv.eq_symm_apply]

variable {G : Type} [Group G] [DecidableEq G] [Nonempty I] {T M : AlgebraData}
  [Nontrivial T] (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
  {D : Finset G → Type} [∀ U, Fintype (D U)] [∀ U, DecidableEq (D U)]
  (u : ChannelFamily M D) (α : G →* (M ≃⋆ₐ[ℂ] M))
  (e : ∀ A, Config A I ≃ D A)

include b in
theorem domain_extend
    (hm : ∀ {A B C : Finset G} (h : Disjoint A B) (d : A ∪ B = C) (i : Config A I) (j : Config B I),
      e C (mergeConfig h d (i,j)) = u.split h d (e A i,e B j))
    (ht : ∀ g A i j, let f := Equiv.mulLeft g
      u.ch (A.map f.toEmbedding) (single (e _ (mapConfig f A i)) (e _ (mapConfig f A j)) 1) =
        α g (u.ch A (single (e A i) (e A j) 1))) :
    ∃ (φ : Channel T M) (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (D A)),
      (∀ g x, φ (S.shift g x) = α g (φ x)) ∧
      (∀ A, u.ch A = projectedRestriction S r φ A) := by
  let v := fun A => (u.ch A).comp (homChannel (A := fullMatrix (Config A I))
    (B := fullMatrix (D A)) (domainReindex (e A)))
  have hv (A i j) : v A (single i j 1) = u.ch A (single (e A i) (e A j) 1) :=
    congrArg (u.ch A).cp (domain_reindex_single (e A) i j)
  obtain ⟨φ,hφ⟩ := word_channel_extension S b v (by
    intro A B C h d i j
    simp only [hv,hm h d]
    exact ((e B).sum_comp (fun k => u.ch C (single (u.split h d (e A i,k))
      (u.split h d (e A j,k)) 1))).trans (u.left h d _ _))
  choose w hw using full_block_equiv S b
  let r := fun A => chartRetract (A := (S.block A).toAlgebraData)
    ((domainReindex (e A).symm).trans (w A))
  refine ⟨φ,r,?_,?_⟩
  · intro g
    let s := localUnits S.site S.commute (baseHom S b)
    apply word_channel_unique S b (φ.comp (homChannel (A := T) (B := T) (S.shift g)))
      ((homChannel (A := M) (B := M) (α g)).comp φ)
    intro A i j
    change φ (S.shift g (tensorWord s i j)) = α g (φ (tensorWord s i j))
    rw [← tensorWord_shift s (Equiv.mulLeft g) (S.shift g)
      (fun a x y => (S.shifted g a _).symm)]
    exact (hφ _ _ _).trans ((hv _ _ _).trans ((ht g A i j).trans
      (congrArg (α g) ((hφ A i j).trans (hv A i j))).symm))
  intro A
  apply channel_ext
  intro X
  change u.ch A X = φ (S.incl A (w A (domainReindex (e A).symm X)))
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => simp only [map_add,hx,hy]
  | h_std_basis i j z =>
    have hz : single i j z = z • single i j (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,map_smul,map_smul,domain_reindex_single,hw,hφ,hv,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]
end
end Entropy
