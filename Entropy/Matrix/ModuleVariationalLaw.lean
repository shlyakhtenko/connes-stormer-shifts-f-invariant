import Entropy.Matrix.ModuleVariationalStationary
import Entropy.Matrix.ModuleVariationalTensor
import Entropy.Matrix.OrbitLeft
import Entropy.Matrix.ChannelUpper
import Entropy.Matrix.ChartMarginal
namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {H F ι I K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Nontrivial F] [DecidableEq ι] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K]
local notation "G" => FreeGroup ι
variable {T : AlgebraData} [Nontrivial T] (S : TensorSystem (FreeGroup ι) T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (π : T →⋆ₐ[ℂ] (F →L[ℂ] F))
  (j : H →ₗᵢ[ℂ] F) (Ω : H)

def moduleOperator (a : operatorData H) : H →L[ℂ] H := a

def moduleForm : T →ₗ[ℂ] (operatorData H) →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun a => ⟪j Ω,π x (j (moduleOperator a Ω))⟫_ℂ
      map_add' := by
        intro a c
        change ⟪j Ω,π x (j (moduleOperator a Ω + moduleOperator c Ω))⟫_ℂ = _
        rw [map_add,map_add,inner_add_right]
      map_smul' := by
        intro c a
        change ⟪j Ω,π x (j (c • moduleOperator a Ω))⟫_ℂ = _
        rw [map_smul,map_smul,inner_smul_right]; rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro a
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,ContinuousLinearMap.add_apply,
      inner_add_right,LinearMap.add_apply]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro a
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_smul,ContinuousLinearMap.smul_apply,
      inner_smul_right,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul]

theorem module_tensor_law
    (hz : ‖j Ω‖ = 1)
    (β : G →* (operatorData H ≃⋆ₐ[ℂ] operatorData H)) (P : OrbitPartition β K)
    (hs : ∀ g a c, moduleForm π j Ω (S.shift g a) (β g c) = moduleForm π j Ω a c)
    (Q : ∀ B : Finset G, LabelPartition (Config B K) (operatorData F))
    (hq : ∀ B i, projectionAtom (Q B) i (j Ω) =
      j (projectionAtom (orbitBlock β P B) i Ω))
    (hc : ∀ B, normalClosure π ≤ (partitionAlgebra (Q B)).commutant)
    (σ : Density I)
    (hp : ∀ A (i k : Config A I),
      vecForm (j Ω) (π (tensorWord (localUnits S.site S.commute (baseHom S b)) k i)) =
        powerEntry σ i k) :
    let W := leftSites S π
    ∃ L : Finset (G ⊕ G) → ℝ, Submodular L ∧
      (∀ t U, L (U.map (simultaneous t).toEmbedding) = L U) ∧
      (∀ A B, pairEval L A B = partitionJoint (Q B) (j Ω) W A) ∧
      (∀ A, pairEval L A ∅ = siteConditional (j Ω) W A ⊥) ∧
      ∀ A, siteConditional (j Ω) W A ⊥ = size A * vonEntropy σ := by
  intro W
  let ψ := homChannel (A := T) (B := T) (StarAlgHom.id ℂ T)
  obtain ⟨l,hl,ht⟩ := covariant_tensor_family S.site S.commute (baseHom S b) ψ
  have hs' (g) : Translates l (Equiv.mulLeft g) (S.shift g) :=
    fun A => ⟨mapConfig (Equiv.mulLeft g) A,ht (Equiv.mulLeft g) (S.shift g)
      (S.shift g) (fun a x => (S.shifted g a x).symm) (fun _ => rfl) A⟩
  choose w hw using full_block_equiv S b
  let g := fun A => π.comp ((S.incl A).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) (w A)))
  have hg (A : Finset G) : representsFactor (sitesJoin W A) (g A) := block_represents S π A (w A)
  have he (A : Finset G) (i k : Config A I) : siteUnit (g A) i k =
      π (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) :=
    congrArg π (hw A i k)
  have hcomm (A B : Finset G) : sitesJoin W A ≤ (partitionAlgebra (Q B)).commutant := by
    refine (sitesJoin_mono W (Set.subset_univ _)).trans ?_
    rw [sites_full]
    exact hc B
  have hform (A B) (i k : Config A I) (a c : Config B K) :
      moduleForm π j Ω (l.ch A (single k i 1)) ((orbitChannels β P).ch B (single a c 1)) =
        if a = c then vecForm (j Ω) (siteUnit (g A) k i * projectionAtom (Q B) a) else 0 := by
    rw [hl,he]
    change moduleForm π j Ω _ (labelChannel (orbitBlock β P B) (single a c 1)) = _
    rw [label_single]
    split
    · change ⟪j Ω,π _ (j (projectionAtom (orbitBlock β P B) a Ω))⟫_ℂ = _
      rw [← hq]
      rfl
    · exact map_zero _
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := module_joint_entropy (moduleForm π j Ω) l
    (orbitChannels β P) S.shift β hs hs' (orbit_translates β P) W _ hz Q g hg hcomm hform
  refine ⟨L,h₁,h₂,h₃,h₄,?_⟩
  intro A
  have hb : sitesJoin W A ≤ (⊥ : VonNeumannAlgebra F).commutant := vn_commute_flip bot_le
  rw [siteConditional,factor_entropy_eq (g A) (hg A) _ hz hb,traceConditional,sup_bot_eq,
    matrix_divergence (g A) (hg A) _ hz,sub_sub_cancel]
  apply power_entropy σ
  intro i k
  change vecForm (j Ω) (siteUnit (g A) k i) = _
  rw [he,hp]
end
end Entropy
