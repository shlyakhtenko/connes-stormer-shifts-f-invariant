import Entropy.Matrix.CentralGenerating
import Entropy.Matrix.StateCentralizer
import Entropy.Matrix.LiftChannel

namespace Entropy
open Matrix
open scoped InnerProductSpace
noncomputable section
variable {G I : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (ω : T →L[ℂ] ℂ) (q : I → ℝ)
  (hp : ∀ A (i k : Config A I),
    ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then configMass (fun x => (q x : ℂ)) i else 0)
  (P : Channel T T) (hP : ∀ A (i k : Config A I),
    P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if blockWeight q i = blockWeight q k then
        tensorWord (localUnits S.site S.commute (baseHom S b)) i k else 0)

include hp hP in
theorem spectral_local_trace (U) (a c : S.block U) :
    ω (P (S.incl U a) * S.incl U c) = ω (S.incl U c * P (S.incl U a)) := by
  obtain ⟨w,hw⟩ := full_block_equiv S b U
  let j := (S.incl U).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) w)
  have hj (i k : Config U I) : j (single i k 1) =
      tensorWord (localUnits S.site S.commute (baseHom S b)) i k := hw i k
  have ht (i k : Config U I) : ω (j (single i k 1)) =
      if i = k then (productEigenvalue q U i : ℂ) else 0 := by
    rw [hj,hp]
    simp [configMass,productEigenvalue]
  have hloc (X : Matrix (Config U I) (Config U I) ℂ) :
      P (j X) = j (pinch (eigenLabel q U) X) := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => simp only [map_add,hx,hy]
    | h_std_basis i k t =>
      have he : single i k t = t • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [he,map_smul,map_smul,map_smul,map_smul,hj,hP,pinch_single]
      simp only [eigen_label_eq]
      split <;> simp [hj]
  obtain ⟨X,rfl⟩ := w.surjective a
  obtain ⟨Y,rfl⟩ := w.surjective c
  change ω (P (j X) * j Y) = ω (j Y * P (j X))
  rw [hloc,← map_mul,← map_mul,local_diagonal_trace j ω _ ht,local_diagonal_trace j ω _ ht]
  let Z := pinch (eigenLabel q U) X
  have hc := ((spectral_block_iff q U Z).mpr (pinch_twice _ _)).eq
  change (eigenDensity q U * (Z * Y)).trace = (eigenDensity q U * (Y * Z)).trace
  rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

include hp hP in
theorem spectral_global_trace (x y : T) : ω (P x * y) = ω (y * P x) := by
  have hd : Dense (localElements S) := S.dense
  have hc := channel_continuous P
  refine hd.denseRange_val.induction_on (p := fun z => ω (P z * y) = ω (y * P z))
    x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨a,ha⟩
  refine hd.denseRange_val.induction_on (p := fun z => ω (P a * z) = ω (z * P a))
    y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨c,hc'⟩
  obtain ⟨U,hu⟩ := Set.mem_iUnion.mp ha
  obtain ⟨V,hv⟩ := Set.mem_iUnion.mp hc'
  obtain ⟨a',ha'⟩ := block_inclusion S (Finset.subset_union_left (s₁ := U) (s₂ := V)) hu
  obtain ⟨c',hc''⟩ := block_inclusion S (Finset.subset_union_right (s₁ := U) (s₂ := V)) hv
  change ω (P a * c) = ω (c * P a)
  rw [← ha',← hc'']
  exact spectral_local_trace S b ω q hp P hP _ a' c'

attribute [local instance] vpGroup vpSpace
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hw : ∀ x, ⟪ξ,π x ξ⟫_ℂ = ω x)

include hp hP hw in
theorem centralizer_channel :
    let C := stateCentralizer (normalClosure π) ξ
    ∃ φ : Channel T (vnData C), ∀ x, (φ x : C.toStarSubalgebra).val = π (P x) := by
  intro C
  let N := normalClosure π
  let f : C.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra :=
    C.toStarSubalgebra.subtype.codRestrict _ (fun a => ((stateCentralizer_iff N ξ _).mp a.property).1)
  let u := (homChannel (A := T) (B := vnData N) (normalInclusion π)).comp P
  have hi : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun y : N.toStarSubalgebra => y.val) h)
  have hu (x : T) : ∃ y, f y = u x :=
    ⟨⟨_,centralizer_of_trace ξ π ω hw (P x) (spectral_global_trace S b ω q hp P hP x)⟩,rfl⟩
  obtain ⟨φ,hφ⟩ := lift_channel (M := vnData C) (N := vnData N) f hi u hu
  exact ⟨φ,fun x => congrArg Subtype.val (hφ x)⟩

include hp hP hw in
theorem centralizer_generation (hu : ω 1 = 1) (hd : DenseRange (fun x => π x ξ))
    (hs : ∀ g x, P (S.shift g x) = S.shift g (P x)) :
    let C := stateCentralizer (normalClosure π) ξ
    ∀ (α : G →* (vnData C ≃⋆ₐ[ℂ] vnData C))
      (U : G →* (H ≃ₗᵢ[ℂ] H)),
      (∀ g x, (U g).conjStarAlgEquiv (π x) = π (S.shift g x)) →
      (∀ g (a : C.toStarSubalgebra), (α g a : C.toStarSubalgebra).val =
        (U g).conjStarAlgEquiv a.val) →
      ∃ φ : Channel T (vnData C), (∀ x, (φ x : C.toStarSubalgebra).val = π (P x)) ∧
        Generating (concretePredual C) S α φ := by
  intro C α U hU hα
  obtain ⟨φ,hφ⟩ := centralizer_channel S b ω q hp P hP π ξ hw
  refine ⟨φ,hφ,?_⟩
  have hc (a : C.toStarSubalgebra) := (stateCentralizer_iff (normalClosure π) ξ _).mp a.property
  refine central_product_generating (M := vnData C) (concretePredual C) S α φ π
    C.toStarSubalgebra.subtype ξ ?_ Subtype.val_injective (vn_normal C) hd
    (fun a => (hc a).1) ω hw hu b q hp P hP hφ
    (fun a x => (hc a).2 _ (normalInclusion π x).property)
  intro g x
  apply Subtype.ext
  change (φ (S.shift g x) : C.toStarSubalgebra).val = (α g (φ x) : C.toStarSubalgebra).val
  rw [hα,hφ,hφ,hs,hU]

variable (N : VonNeumannAlgebra H)
theorem centralizer_covariant (U : H ≃ₗᵢ[ℂ] H) (hf : U ξ = ξ)
    (hn : ∀ a, a ∈ N ↔ U.conjStarAlgEquiv a ∈ N) (a : H →L[ℂ] H) :
    a ∈ stateCentralizer N ξ ↔ U.conjStarAlgEquiv a ∈ stateCentralizer N ξ := by
  let θ := U.conjStarAlgEquiv
  have he (x : H →L[ℂ] H) : ⟪ξ,θ x ξ⟫_ℂ = ⟪ξ,x ξ⟫_ℂ := by
    change ⟪ξ,U (x (U.symm ξ))⟫_ℂ = _
    rw [show U.symm ξ = ξ from U.symm_apply_eq.mpr hf.symm]
    exact (congrArg (fun y => ⟪y,U (x ξ)⟫_ℂ) hf.symm).trans (U.inner_map_map _ _)
  have hv (x y : H →L[ℂ] H) : ⟪ξ,θ x (θ y ξ)⟫_ℂ = ⟪ξ,x (y ξ)⟫_ℂ := by
    rw [← ContinuousLinearMap.mul_apply,← map_mul,he]
    rfl
  rw [stateCentralizer_iff,stateCentralizer_iff,hn a]
  apply and_congr_right
  intro _
  constructor
  · intro h b hb
    obtain ⟨x,rfl⟩ := θ.surjective b
    exact (hv a x).trans ((h x ((hn x).mpr hb)).trans (hv x a).symm)
  · intro h b hb
    exact (hv a b).symm.trans ((h (θ b) ((hn b).mp hb)).trans (hv b a))

end
end Entropy
