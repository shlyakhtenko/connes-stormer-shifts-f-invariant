import Entropy.Matrix.ModuleVariationalSubspace
namespace Entropy
open VonNeumannAlgebra Set WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {H F ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [DecidableEq ι]
local notation "E" => PiLp 2 (fun _ : ι => F)
variable (A : VonNeumannAlgebra H) (B : VonNeumannAlgebra F)
  (j : H →ₗᵢ[ℂ] PiLp 2 (fun _ : ι => F))

def moduleSpan := (Submodule.span ℂ {w | ∃ x ∈ B.commutant, ∃ z, w = amplify x (j z)}).topologicalClosure

omit [CompleteSpace H] [DecidableEq ι] in
theorem module_span_mem (z : H) : j z ∈ moduleSpan B j :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1,B.commutant.one_mem,z,rfl⟩)

omit [CompleteSpace H] [DecidableEq ι] in
theorem module_span_invariant (x : F →L[ℂ] F) (hx : x ∈ B.commutant) :
    ∀ z ∈ moduleSpan B j, amplify x z ∈ moduleSpan B j := by
  let R := Submodule.span ℂ {w | ∃ y ∈ B.commutant, ∃ a, w = amplify y (j a)}
  apply Set.MapsTo.closure (s := (R : Set E)) (t := (R : Set E)) _ (amplify x).continuous
  intro z hz
  change z ∈ R at hz
  change amplify x z ∈ R
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact R.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact R.add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact R.smul_mem c ha
  | mem _ h =>
    obtain ⟨y,hy,a,rfl⟩ := h
    exact Submodule.subset_span ⟨x*y,B.commutant.mul_mem hx hy,a,rfl⟩

variable (L : Submodule ℂ F) (hj : ∀ z i, j z i ∈ L)
  (he : ∀ x ∈ B.commutant, ∃ a ∈ A, ∀ z i, ∀ w ∈ L,
    ⟪w,x (j z i)⟫_ℂ = ⟪w,j (a z) i⟫_ℂ)

include he hj in
omit [DecidableEq ι] in
theorem module_span_compression (x : F →L[ℂ] F) (hx : x ∈ B.commutant) :
    ∃ a ∈ A, ∀ u v, ⟪j u,amplify x (j v)⟫_ℂ = ⟪u,a v⟫_ℂ := by
  obtain ⟨a,ha,h⟩ := he x hx
  refine ⟨a,ha,fun u v => ?_⟩
  rw [← j.inner_map_map u (a v),PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _ => h v i _ (hj u i))

include he hj in
theorem module_span_slot (S : Submodule ℂ E) [CompleteSpace S] (hs : S = moduleSpan B j)
    (hin : ∀ z, j z ∈ S) (i : ι) (w : F) (hw : w ∈ L) :
    cornerSlot S i w ∈ (cornerEmbedding S j hin).range := by
  let b := j.toContinuousLinearMap.adjoint (oneSlot i w)
  have hb (a : H) : ⟪w,j a i⟫_ℂ = ⟪b,a⟫_ℂ := by
    unfold b
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (finite_slot_pair_left (j a) i w).symm
  have horth (z : E) (hz : z ∈ S) : ⟪oneSlot i w - j b,z⟫_ℂ = 0 := by
    rw [hs] at hz
    refine closure_minimal (s := (Submodule.span ℂ
      {u | ∃ x ∈ B.commutant, ∃ v, u = amplify x (j v)} : Set E))
      (t := {u | ⟪oneSlot i w - j b,u⟫_ℂ = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hz
    intro y hy
    change ⟪oneSlot i w - j b,y⟫_ℂ = 0
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [inner_add_right,h,k,zero_add]
    | smul _ _ _ h => rw [inner_smul_right,h,mul_zero]
    | mem _ h =>
      obtain ⟨x,hx,v,rfl⟩ := h
      obtain ⟨a,_,ha⟩ := he x hx
      have heq : ⟪j b,amplify x (j v)⟫_ℂ = ⟪j b,j (a v)⟫_ℂ := by
        rw [PiLp.inner_apply,PiLp.inner_apply]
        exact Finset.sum_congr rfl (fun k _ => ha v k _ (hj b k))
      rw [inner_sub_left,finite_slot_pair_left,amplify_apply,ha v i w hw,heq,hb,j.inner_map_map,sub_self]
  refine ⟨b,Subtype.ext ?_⟩
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hin b) horth).symm
end
end Entropy
