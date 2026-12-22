import Entropy.Matrix.ModuleVariationalSpan
namespace Entropy
open VonNeumannAlgebra Set WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {H F ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "E" => PiLp 2 (fun _ : ι => F)

theorem module_corner_lift (A : VonNeumannAlgebra H) (B : VonNeumannAlgebra F)
    (ξ : F) (j : H →ₗᵢ[ℂ] E)
    (ht : ∀ a ∈ B, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen B ξ t x →
      vecForm ξ (a*x) = vecForm ξ (x*a)) → a ∈ stateCentralizer B ξ)
    (hj : ∀ z i, j z i ∈ vectorOrbit (stateCentralizer B ξ) ξ)
    (he : ∀ x ∈ B.commutant, ∃ a ∈ A, ∀ z i, ∀ w ∈ vectorOrbit (stateCentralizer B ξ) ξ,
      ⟪w,x (j z i)⟫_ℂ = ⟪w,j (a z) i⟫_ℂ)
    (hi : ∀ a ∈ A, ∃ x ∈ B.commutant, (∀ z, amplify x (j z) = j (a z)) ∧
      (∀ z, amplify (star x) (j z) = j (star a z)))
    (o : ι) (ho : ∀ z, oneSlot o z ∈ moduleSpan B j)
    {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {I : J → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (P : ∀ k, LabelPartition (I k) (operatorData H))
    (C : VonNeumannAlgebra H) (hp : sSup (range (fun k => partitionAlgebra (P k))) = C)
    (hm : Monotone (fun k => partitionAlgebra (P k)))
    (hs : C ≤ A.commutant) (hab : C ≤ C.commutant)
    (hmax : ∀ x ∈ A.commutant, x ∈ C.commutant → x ∈ C) :
    let S := moduleSpan B j
    letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let M := frameAction B (cornerSlot S)
    let u := cornerEmbedding S j (module_span_mem B j)
    (∀ x ∈ A, ∃ y ∈ M, (∀ a, y (u a) = u (x a)) ∧ (∀ a, star y (u a) = u (star x a))) ∧
    (∀ y ∈ M, ∃ x ∈ A, ∀ a b, ⟪u a,y (u b)⟫_ℂ = ⟪a,x b⟫_ℂ) ∧
    ∃ Q : ∀ k, LabelPartition (I k) (operatorData S),
      (∀ k r a, projectionAtom (Q k) r (u a) = u (projectionAtom (P k) r a)) ∧
      Monotone (fun k => partitionAlgebra (Q k)) ∧
      let D := sSup (range (fun k => partitionAlgebra (Q k)))
      D = (D ⊔ M).commutant := by
  intro S M u
  letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let V := cornerSlot S
  have hv := corner_slot_sum S
  have hcom := corner_slot_commutes S B (module_span_invariant B j)
  have h0 (z) : (V o).adjoint (V o z) = z := by
    unfold V
    rw [corner_slot_adjoint]
    change S.starProjection (oneSlot o z) o = z
    rw [Submodule.starProjection_eq_self_iff.mpr (ho z),slot_apply,if_pos rfl]
  have hinc (x) (hx : x ∈ A) : ∃ y ∈ M, (∀ a, y (u a) = u (x a)) ∧
      (∀ a, star y (u a) = u (star x a)) := by
    obtain ⟨b,hb,h₁,h₂⟩ := hi x hx
    obtain ⟨y,hy,hy'⟩ := corner_action_column S B (module_span_invariant B j) b hb
    refine ⟨y,hy,fun a => Subtype.ext ((hy' (u a)).trans (h₁ a)),fun a => ?_⟩
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    change ⟪(y z).val,j a⟫_ℂ = ⟪z.val,j (star x a)⟫_ℂ
    rw [hy',amplify_inner,h₂]
  have hcomp (y) (hy : y ∈ M) : ∃ x ∈ A, ∀ a b, ⟪u a,y (u b)⟫_ℂ = ⟪a,x b⟫_ℂ := by
    obtain ⟨x,hx,_,hr⟩ := module_action_extract B V o h0 y hy
    obtain ⟨a,ha,heq⟩ := module_span_compression A B j _ hj he x hx
    refine ⟨a,ha,fun w z => ?_⟩
    have hz : (y (u z)).val = amplify x (j z) := by
      apply PiLp.ext
      intro i
      simpa only [V,corner_slot_adjoint,amplify_apply] using hr i (u z)
    change ⟪j w,(y (u z)).val⟫_ℂ = _
    rw [hz,heq]
  have hl := module_span_slot A B j _ hj he S rfl (module_span_mem B j)
  have hr (i) (z) (hz : z ∈ u.range) :
      (V i).adjoint z ∈ vectorOrbit (stateCentralizer B ξ) ξ := by
    obtain ⟨w,rfl⟩ := hz
    unfold V
    rw [corner_slot_adjoint]
    exact hj w i
  have hc (i l) : (V i).adjoint.comp (V l) ∈ stateCentralizer B ξ :=
    (module_orbit_central B ξ ht (hcom i l)).mpr (hr i _ (hl l _ (orbit_self ξ _)))
  refine ⟨hinc,hcomp,module_induced_masa A M u ?_ hcomp
    (corner_slot_span S B (module_span_invariant B j) j (module_span_mem B j) rfl A.commutant)
    B ξ ht V hv hc (module_action_entry B V hv hcom) (module_block_mem B V)
    hl hr P C hp hm hs hab hmax⟩
  intro a ha
  obtain ⟨y,hy,h,_⟩ := hinc a ha
  exact ⟨y,hy,h⟩
end
end Entropy
