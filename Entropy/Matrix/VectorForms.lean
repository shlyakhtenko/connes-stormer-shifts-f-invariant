import Entropy.Matrix.ProductGNS

namespace Entropy
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 700000
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H)

local notation "B" => N.toStarSubalgebra

def vectorForm (x y : H) : StrongDual ℂ B :=
  let L : B →ₗ[ℂ] ℂ := {
    toFun a := ⟪x,a.val y⟫_ℂ
    map_add' a b := inner_add_right _ _ _
    map_smul' c a := inner_smul_right _ _ _ }
  L.mkContinuous (‖x‖ * ‖y‖) fun a => by
    refine (norm_inner_le_norm x (a.val y)).trans ?_
    rw [mul_assoc,mul_comm ‖y‖]
    exact mul_le_mul_of_nonneg_left (a.val.le_opNorm _) (norm_nonneg _)

theorem vectorForm_norm (x y : H) :
    ‖vectorForm N x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  refine (norm_inner_le_norm x (a.val y)).trans ?_
  rw [mul_assoc,mul_comm ‖y‖]
  exact mul_le_mul_of_nonneg_left (a.val.le_opNorm _) (norm_nonneg _)

abbrev vectorSpacePredual : Submodule ℂ (StrongDual ℂ B) :=
  (Submodule.span ℂ (Set.range (fun z : H × H => vectorForm N z.1 z.2))).topologicalClosure

local instance vpGroup : NormedAddCommGroup (vectorSpacePredual N) :=
  (vectorSpacePredual N).normedAddCommGroup

local instance vpSpace : NormedSpace ℂ (vectorSpacePredual N) :=
  (vectorSpacePredual N).normedSpace

instance vectorComplete : CompleteSpace (vectorSpacePredual N) := by
  unfold vectorSpacePredual
  infer_instance

def preVector (x y : H) : vectorSpacePredual N :=
  ⟨vectorForm N x y,Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨(x,y),rfl⟩)⟩

def vectorMap (x : H) : H →L[ℂ] vectorSpacePredual N :=
  let L : H →ₗ[ℂ] vectorSpacePredual N := {
    toFun y := preVector N x y
    map_add' y z := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro a
      change ⟪x,a.val (y+z)⟫_ℂ = ⟪x,a.val y⟫_ℂ + ⟪x,a.val z⟫_ℂ
      rw [map_add,inner_add_right]
    map_smul' c y := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro a
      change ⟪x,a.val (c • y)⟫_ℂ = c • ⟪x,a.val y⟫_ℂ
      rw [map_smul,inner_smul_right,smul_eq_mul] }
  L.mkContinuous ‖x‖ (fun y => by exact vectorForm_norm N x y)

variable (F : StrongDual ℂ (vectorSpacePredual N))

def vectorRiesz (x : H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (F.comp (vectorMap N x))

theorem vectorRiesz_inner (x y : H) :
    ⟪vectorRiesz N F x,y⟫_ℂ = F (preVector N x y) :=
  by
    change ⟪(InnerProductSpace.toDual ℂ H).symm (F.comp (vectorMap N x)),y⟫_ℂ = (F.comp (vectorMap N x)) y
    exact InnerProductSpace.toDual_symm_apply

theorem vectorRiesz_norm (x : H) : ‖vectorRiesz N F x‖ ≤ ‖F‖ * ‖x‖ := by
  rw [vectorRiesz,LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  exact vectorForm_norm N x y

def rieszOp : H →L[ℂ] H :=
  let L : H →ₗ[ℂ] H := {
    toFun := vectorRiesz N F
    map_add' x y := by
      apply ext_inner_right ℂ
      intro z
      rw [inner_add_left,vectorRiesz_inner,vectorRiesz_inner,vectorRiesz_inner,← map_add]
      congr 1
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro a
      exact inner_add_left _ _ _
    map_smul' c x := by
      apply ext_inner_right ℂ
      intro z
      simp only [RingHom.id_apply,inner_smul_left,vectorRiesz_inner]
      rw [← smul_eq_mul,← map_smul]
      congr 1
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro a
      exact inner_smul_left _ _ _ }
  L.mkContinuous ‖F‖ (vectorRiesz_norm N F)

theorem vector_operator (x y : H) :
    ⟪x,(rieszOp N F).adjoint y⟫_ℂ = F (preVector N x y) := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact vectorRiesz_inner N F x y

theorem vector_operator_mem : (rieszOp N F).adjoint ∈ N := by
  change _ ∈ (N : Set (H →L[ℂ] H))
  rw [← N.centralizer_centralizer,Set.mem_centralizer_iff]
  intro b hb
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,vector_operator,vector_operator]
  congr 1
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro a
  change ⟪b.adjoint x,a.val y⟫_ℂ = ⟪x,a.val (b y)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun t : H →L[ℂ] H => ⟪x,t y⟫_ℂ)
    ((Set.mem_centralizer_iff.mp hb) a.val a.property).symm

end
end Entropy
