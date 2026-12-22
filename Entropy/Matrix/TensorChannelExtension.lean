import Entropy.Matrix.TensorExtension
import Mathlib.Analysis.CStarAlgebra.Hom

namespace Entropy
noncomputable section
variable {G : Type} [Group G] {T M : AlgebraData} (S : TensorSystem G T)
  (u : ∀ A, Channel (S.block A).toAlgebraData M)
  (hu : ∀ A B (h : A ⊆ B) x, u B (includeBlock S h x) = u A x)

include hu in
theorem local_channel_extension :
    ∃ f : T → M, Continuous f ∧ ∀ A x, f (S.incl A x) = u A x := by
  classical
  have hd : Dense (localElements S) := S.dense
  have ex (x : localElements S) : ∃ A, ∃ a, S.incl A a = x.val :=
    Set.mem_iUnion.mp x.property
  choose A a ha using ex
  let F := fun x => u (A x) (a x)
  have hF (x : localElements S) (B) (b : S.block B) (hb : S.incl B b = x.val) :
      F x = u B b := by
    let C := A x ∪ B
    have h₁ : A x ⊆ C := Finset.subset_union_left
    have h₂ : B ⊆ C := Finset.subset_union_right
    have he : includeBlock S h₁ (a x) = includeBlock S h₂ b := by
      apply S.embeds C
      rw [includeBlock_apply,includeBlock_apply,ha,hb]
    unfold F
    rw [← hu _ C h₁,← hu B C h₂,he]
  have hl : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    obtain ⟨B,b,c,hb,hc⟩ := local_pair S x y
    rw [hF x B b hb,hF y B c hc,Subtype.dist_eq,← hb,← hc,dist_eq_norm,dist_eq_norm,
      ← map_sub,← map_sub,NonUnitalStarAlgHom.norm_map _ (S.embeds B)]
    simpa using (show ‖u B (b - c)‖ ≤ ‖b - c‖ from
      channel_contraction (u B) _)
  refine ⟨hd.extend F,(hd.uniformContinuous_extend hl.uniformContinuous).continuous,?_⟩
  intro B b
  let x : localElements S := ⟨S.incl B b,Set.mem_iUnion.mpr ⟨B,b,rfl⟩⟩
  exact (hd.extend_of_ind hl.uniformContinuous x).trans (hF x B b rfl)

theorem local_matrix_lift (n : ℕ) (x : Fin n → Fin n → localElements S) :
    ∃ A, ∃ y : CStarMatrix (Fin n) (Fin n) (S.block A),
      ∀ i j, S.incl A (y i j) = (x i j).val := by
  classical
  have hx (i j) : ∃ A, ∃ a, S.incl A a = (x i j).val :=
    Set.mem_iUnion.mp (x i j).property
  choose A a ha using hx
  let B := Finset.univ.biUnion (fun i => Finset.univ.biUnion (A i))
  have h (i j) : A i j ⊆ B := fun _ ht =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ht⟩⟩
  refine ⟨B,CStarMatrix.ofMatrix (fun i j => includeBlock S (h i j) (a i j)),?_⟩
  intro i j
  exact (includeBlock_apply S (h i j) (a i j)).trans (ha i j)

theorem local_channel_positive (f : T → M) (hf : Continuous f)
    (he : ∀ A x, f (S.incl A x) = u A x) (n : ℕ)
    (X : CStarMatrix (Fin n) (Fin n) T) (hx : 0 ≤ X) : 0 ≤ X.map f := by
  obtain ⟨Y,rfl⟩ := star_factor hx
  have hd : Dense (localElements S) := S.dense
  have hr : DenseRange (fun x : Fin n → Fin n → localElements S =>
      (CStarMatrix.ofMatrix (fun i j => (x i j).val) : CStarMatrix (Fin n) (Fin n) T)) := by
    exact DenseRange.piMap (ι := Fin n) (X := fun _ => Fin n → localElements S)
      (Y := fun _ => Fin n → T) (f := fun _ => Pi.map (fun _ => @Subtype.val T (localElements S)))
      (fun _ => DenseRange.piMap (fun _ => hd.denseRange_val))
  have hmap : Continuous (fun Z : CStarMatrix (Fin n) (Fin n) T => Z.map f) := by
    change Continuous (fun Z : Fin n → Fin n → T => fun i j => f (Z i j))
    fun_prop
  refine hr.induction_on (p := fun z => 0 ≤ (star z * z).map f) Y
    (isClosed_le continuous_const (hmap.comp (by fun_prop))) ?_
  intro x
  obtain ⟨A,y,hy⟩ := local_matrix_lift S n x
  have e : (star (CStarMatrix.ofMatrix (fun i j => (x i j).val)) *
      CStarMatrix.ofMatrix (fun i j => (x i j).val)).map f = (star y * y).map (u A) := by
    apply CStarMatrix.ext
    intro i j
    simp only [CStarMatrix.map_apply,CStarMatrix.mul_apply,CStarMatrix.star_apply,
      CStarMatrix.ofMatrix_apply,← hy,← map_star,← map_mul,← map_sum,he]
  rw [e]
  exact (u A).cp.map_cstarMatrix_nonneg' n _ (star_mul_self_nonneg y)

include hu in
theorem tensor_channel_extension :
    ∃ φ : Channel T M, ∀ A x, φ (S.incl A x) = u A x := by
  obtain ⟨f,hf,h⟩ := local_channel_extension S u hu
  have hd : Dense (localElements S) := S.dense
  have ha : ∀ x y, f (x + y) = f x + f y := by
    refine hd.denseRange_val.induction_on₂ (p := fun x y => f (x + y) = f x + f y)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x y
    obtain ⟨B,b,c,hb,hc⟩ := local_pair S x y
    rw [← hb,← hc,← map_add,h,h,h,map_add]
  have hs (z : ℂ) (x : T) : f (z • x) = z • f x := by
    refine hd.denseRange_val.induction_on (p := fun y => f (z • y) = z • f y) x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y
    obtain ⟨A,a,ha⟩ := Set.mem_iUnion.mp y.property
    rw [← ha,← map_smul,h,h,map_smul]
  have h1 : f 1 = 1 := by
    simpa only [map_one,(u ∅).unital] using h ∅ 1
  let L : T →ₗ[ℂ] M := { toFun := f, map_add' := ha, map_smul' := hs }
  exact ⟨⟨{ toLinearMap := L, map_cstarMatrix_nonneg' := local_channel_positive S u f hf h },h1⟩,h⟩

end
end Entropy
