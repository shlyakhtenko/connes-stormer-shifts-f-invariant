import Entropy.Matrix.BlockChannel
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.SimpleRing.Basic
import Entropy.Matrix.TwoSite
import Entropy.Matrix.Retract
namespace Entropy
open Matrix Finset
noncomputable section
variable {G F : Type} [DecidableEq G] {T : AlgebraData} (s : SiteUnits G F T)
  [DecidableEq F]

theorem word_multiply (hm : ∀ g i j k l, s.unit g i j * s.unit g k l =
    if j = k then s.unit g i l else 0)
    (U : Finset G) (x y z w : Config U F) :
    tensorWord s x y * tensorWord s z w = if y = z then tensorWord s x w else 0 := by
  have hc : Set.Pairwise (↑U : Set G) (fun i j =>
      Commute (wordEntry s z w i) (wordEntry s x y j)) := by
    intro i hi j hj hne
    simp only [wordEntry,dif_pos (show i ∈ U from hi),dif_pos (show j ∈ U from hj)]
    exact s.comm i j hne _ _ _ _
  unfold tensorWord
  rw [← Finset.noncommProd_mul_distrib _ _ _ _ hc]
  split
  next h =>
    subst z
    apply Finset.noncommProd_congr rfl
    intro i hi
    simp only [Pi.mul_apply,wordEntry,dif_pos hi,hm,if_true]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_noncommProd_erase U i.property]
    simp only [Pi.mul_apply,wordEntry,dif_pos i.property,hm,if_neg hi,zero_mul]

variable {B : AlgebraData} [Fintype F]
theorem multiplicative_units (v : Channel (fullMatrix F) B)
    (h : ∀ i j k l, v (single i j 1) * v (single k l 1) =
      if j = k then v (single i l 1) else 0) (X Y : Matrix F F ℂ) :
    v (X * Y) = v X * v Y := by
  have he (i j : F) (z : ℂ) : v (single i j z) = z • v (single i j 1) := by
    simpa [Matrix.smul_single] using map_smul v.cp z (single i j 1)
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X X' hx hx' => rw [add_mul,map_add,hx,hx',map_add,add_mul]
  | h_std_basis i j z =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add Y Y' hy hy' => rw [mul_add,map_add,hy,hy',map_add,mul_add]
    | h_std_basis k l w =>
      by_cases hj : j = k
      · subst k
        rw [single_mul_single_same,he,he i j z,he j l w,smul_mul_assoc,mul_smul_comm,
          h,if_pos rfl,smul_smul]
      · rw [single_mul_single_of_ne z i j k hj,map_zero,he i j z,he k l w,
          smul_mul_assoc,mul_smul_comm,h,if_neg hj,smul_zero,smul_zero]

def homOfUnits (v : Channel (fullMatrix F) B)
    (h : ∀ i j k l, v (single i j 1) * v (single k l 1) =
      if j = k then v (single i l 1) else 0) : Matrix F F ℂ →⋆ₐ[ℂ] B where
  toFun := v
  map_zero' := map_zero v.cp
  map_one' := v.unital
  map_add' := map_add v.cp
  map_mul' := multiplicative_units v h
  commutes' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul,v.unital]
  map_star' := channel_star v

variable [Group G] [Nonempty F] (S : TensorSystem G T)
  (b : Matrix F F ℂ ≃⋆ₐ[ℂ] S.base)

def baseHom : Channel (fullMatrix F) S.base.toAlgebraData := homChannel b

omit [DecidableEq G] [Nonempty F] in
theorem mapped_units (g : G) (i j k l : F) :
    let m := localUnits S.site S.commute (baseHom S b)
    m.unit g i j * m.unit g k l = if j = k then m.unit g i l else 0 := by
  change S.site g (b (single i j 1)) * S.site g (b (single k l 1)) =
    if j = k then S.site g (b (single i l 1)) else 0
  rw [← map_mul,← map_mul]
  by_cases h : j = k
  · subst k
    rw [single_mul_single_same,one_mul,if_pos rfl]
  · rw [single_mul_single_of_ne (1 : ℂ) i j k h,map_zero,map_zero,if_neg h]

include b in
omit [Nonempty F] in
theorem full_block_dimension (U : Finset G) :
    Module.finrank ℂ (Matrix (Config U F) (Config U F) ℂ) =
      Module.finrank ℂ (S.block U) := by
  rw [S.dimension,← b.toAlgEquiv.toLinearEquiv.finrank_eq,Module.finrank_matrix,Module.finrank_matrix]
  simp [Config,mul_pow]

theorem full_block_equiv [Nontrivial T] (U : Finset G) :
    ∃ w : Matrix (Config U F) (Config U F) ℂ ≃⋆ₐ[ℂ] S.block U, ∀ i j,
      S.incl U (w (single i j 1)) =
        tensorWord (localUnits S.site S.commute (baseHom S b)) i j := by
  obtain ⟨w,hw⟩ := block_channel S (baseHom S b) U
  have hm (i j k l : Config U F) :
      w (single i j 1) * w (single k l 1) = if j = k then w (single i l 1) else 0 := by
    apply S.embeds U
    rw [map_mul,hw,hw,word_multiply _ (mapped_units S b)]
    split <;> simp only [hw,map_zero]
  let f := homOfUnits w hm
  letI : Nontrivial (S.block U).carrier := ⟨⟨0,1,fun h => by
    have h' := congrArg (S.incl U) h
    rw [map_zero,map_one] at h'
    exact zero_ne_one h'⟩⟩
  have hi : Function.Injective f := RingHom.injective f.toRingHom
  have hs : Function.Surjective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (full_block_dimension S b U)).mp hi
  exact ⟨StarAlgEquiv.ofBijective f ⟨hi,hs⟩,hw⟩

variable {M : AlgebraData}

def chartRetract {A : AlgebraData} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : Matrix ι ι ℂ ≃⋆ₐ[ℂ] A) : MatrixRetract A ι where
  project := homChannel w
  embed := homChannel w.symm
  retract := w.apply_symm_apply

include b in
theorem full_chart [Nontrivial T] (φ : Channel T M) (α : G →* (M ≃⋆ₐ[ℂ] M))
    (he : ∀ g x, φ (S.shift g x) = α g (φ x)) :
    ∃ (r : ∀ U, MatrixRetract (S.block U).toAlgebraData (Config U F))
      (v : ChannelFamily M (fun U : Finset G => Config U F)),
      (∀ A, v.ch A = projectedRestriction S r φ A) ∧
      ∀ g, Translates v (Equiv.mulLeft g) (α g) := by
  choose w hw using full_block_equiv S b
  let r := fun U => chartRetract (A := (S.block U).toAlgebraData) (w U)
  let inc := fun U => (homChannel (A := (S.block U).toAlgebraData) (B := T)
    (S.incl U)).comp (r U).project
  let m := localUnits S.site S.commute (baseHom S b)
  have hi : ∀ U i j, inc U (single i j 1) = tensorWord m i j := hw
  refine ⟨r,tensorFamily m inc hi φ,fun A => ?_,fun g A => ?_⟩
  · apply channel_ext
    intro x
    rfl
  · refine ⟨mapConfig (Equiv.mulLeft g) A,?_⟩
    exact tensorFamily_shift m (Equiv.mulLeft g) (S.shift g)
      (fun a i j => (S.shifted g a _).symm) inc hi φ (α g) (he g) A

end
end Entropy
