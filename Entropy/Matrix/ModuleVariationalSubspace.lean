import Entropy.Matrix.ModuleVariationalAction
namespace Entropy
open VonNeumannAlgebra Set WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {H F ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [DecidableEq ι]
local notation "E" => PiLp 2 (fun _ : ι => F)
variable (S : Submodule ℂ (PiLp 2 (fun _ : ι => F))) [CompleteSpace S]

def cornerSlot (i : ι) : F →L[ℂ] S := S.orthogonalProjection.comp (oneSlot i)

theorem corner_slot_adjoint (i : ι) (z : S) : (cornerSlot S i).adjoint z = z.val i := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,cornerSlot,ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjection_eq_of_mem_left,finite_slot_pair]

theorem corner_slot_sum (z : S) : ∑ i, cornerSlot S i ((cornerSlot S i).adjoint z) = z := by
  simp only [corner_slot_adjoint]
  simp only [cornerSlot,ContinuousLinearMap.comp_apply,← map_sum,slot_sum]
  exact Submodule.orthogonalProjection_mem_subspace_eq_self z

variable (B : VonNeumannAlgebra F)
  (hi : ∀ x ∈ B.commutant, ∀ z ∈ S, amplify x z ∈ S)

include hi in
omit [DecidableEq ι] in
theorem corner_projection_commutes (x : F →L[ℂ] F) (hx : x ∈ B.commutant) (z : E) :
    S.starProjection (amplify x z) = amplify x (S.starProjection z) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hi x hx _ (S.starProjection_apply_mem z)
  intro w hw
  rw [← map_sub,amplify_inner]
  exact S.starProjection_inner_eq_zero _ _ (hi _ (B.commutant.toStarSubalgebra.star_mem' hx) w hw)

include hi in
theorem corner_slot_commutes (i l : ι) :
    (cornerSlot S i).adjoint.comp (cornerSlot S l) ∈ B := by
  rw [← commutant_commutant B,mem_commutant_iff]
  intro x hx
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.comp_apply,corner_slot_adjoint]
  change x (S.starProjection (oneSlot l z) i) = S.starProjection (oneSlot l (x z)) i
  rw [slot_amplify,corner_projection_commutes S B hi x hx,amplify_apply]

variable (j : H →ₗᵢ[ℂ] PiLp 2 (fun _ : ι => F))
  (hj : ∀ z, j z ∈ S)

def cornerEmbedding (hj : ∀ z, j z ∈ S) : H →ₗᵢ[ℂ] S where
  toFun z := ⟨j z,hj z⟩
  map_add' x y := Subtype.ext (map_add j x y)
  map_smul' r x := Subtype.ext (map_smul j r x)
  norm_map' := j.norm_map

include hi in
theorem corner_action_column (x : F →L[ℂ] F) (hx : x ∈ B.commutant) :
    ∃ y ∈ frameAction B (cornerSlot S), ∀ z : S, (y z).val = amplify x z.val := by
  obtain ⟨y,hy,_,hr⟩ := module_action_exists B _ (corner_slot_sum S) (corner_slot_commutes S B hi) x hx
  refine ⟨y,hy,fun z => PiLp.ext fun i => ?_⟩
  simpa only [corner_slot_adjoint,amplify_apply] using hr i z

include hi hj in
theorem corner_slot_span
    (hspan : S = (Submodule.span ℂ {w | ∃ x ∈ B.commutant, ∃ z, w = amplify x (j z)}).topologicalClosure)
    (A : VonNeumannAlgebra H) :
    DenseRange (inducedSum A (moduleColumns (frameAction B (cornerSlot S)) (cornerEmbedding S j hj)) 1) := by
  let M := frameAction B (cornerSlot S)
  let L := inducedSum A (moduleColumns M (cornerEmbedding S j hj)) 1
  intro z
  let R := Submodule.span ℂ {w | ∃ x ∈ B.commutant, ∃ a, w = amplify x (j a)}
  have hsub : R ≤ LinearMap.range (S.subtype.comp L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,a,rfl⟩
    obtain ⟨y,hy,he⟩ := corner_action_column S B hi x hx
    refine ⟨Finsupp.single (⟨y,hy⟩,a) 1,?_⟩
    rw [LinearMap.comp_apply]
    simp only [L,inducedSum,Finsupp.linearCombination_single,one_smul]
    exact he (cornerEmbedding S j hj a)
  have hz : z.val ∈ closure (R : Set E) := by
    change z.val ∈ R.topologicalClosure
    rw [show R.topologicalClosure = S from hspan.symm]
    exact z.property
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp hz ε hε
  obtain ⟨a,rfl⟩ := hsub hu
  exact ⟨L a,⟨a,rfl⟩,hd⟩
end
end Entropy
