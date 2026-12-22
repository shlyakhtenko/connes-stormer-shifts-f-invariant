import Entropy.Matrix.ModuleVariationalMASA
import Entropy.Matrix.AmplifiedFactor
import Entropy.Matrix.AmbientMASA
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "E" => PiLp 2 (fun _ : ι => H)
variable (M : VonNeumannAlgebra H)

theorem module_amplify_injective : Function.Injective (amplifyHom ι (H := H)) := by
  intro a b h
  apply ContinuousLinearMap.ext
  intro x
  let i := Classical.arbitrary ι
  have he := congrArg (fun z : E →L[ℂ] E => z (oneSlot i x) i) h
  change a (oneSlot i x i) = b (oneSlot i x i) at he
  rwa [slot_apply,if_pos rfl] at he

theorem module_amplify_mem (x : H →L[ℂ] H) :
    amplifyHom ι (H := H) x ∈ amplifiedAlgebra ι M ↔ x ∈ M := by
  refine ⟨fun h => ?_,fun h => amplified_mem ι M h⟩
  obtain ⟨a,ha,he⟩ := amplified_rep ι M h
  exact (module_amplify_injective ι he).symm ▸ ha

omit [Nonempty ι] in
theorem module_slots_dense :
    DenseRange (inducedSum M (fun i : ι => oneSlot i) 1) := by
  apply Function.Surjective.denseRange
  intro z
  refine ⟨∑ i, Finsupp.single (i,z i) (1:ℂ),?_⟩
  rw [map_sum]
  simp only [inducedSum,Finsupp.linearCombination_single,one_smul]
  exact slot_sum z

variable {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
  {I : J → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  (P : ∀ k, LabelPartition (I k) (operatorData H))
  (D : VonNeumannAlgebra H)
  (hp : sSup (range (fun k => partitionAlgebra (P k))) = D)
  (hm : Monotone (fun k => partitionAlgebra (P k)))

include hp hm in
omit [IsDirectedOrder J] [Nonempty J] in
theorem module_amplify_labels :
    ∃ Q : ∀ k, LabelPartition (I k) (operatorData E),
      Monotone (fun k => partitionAlgebra (Q k)) ∧
      sSup (range (fun k => partitionAlgebra (Q k))) = amplifiedAlgebra ι D := by
  let ρ := (amplifyHom ι (H := H)).comp D.toStarSubalgebra.subtype
  have hP (k) : partitionAlgebra (P k) ≤ D := by rw [← hp]; exact le_sSup (mem_range_self k)
  let Q := fun k => moduleLiftPartition D ρ (P k) (hP k)
  have hw (x : D.toStarSubalgebra) (i : ι) (a : H) :
      ρ x (oneSlot i a) = oneSlot i (x.val a) := (slot_amplify _ _ _).symm
  refine ⟨Q,module_lift_refines D ρ P hP _ (module_slots_dense ι D) hw hm,le_antisymm ?_ ?_⟩
  · apply sSup_le
    rintro _ ⟨k,rfl⟩
    exact partition_le _ (fun r => amplified_mem ι D (hP k (partition_mem _ r)))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := amplified_rep ι D hy
  exact module_column_image D ρ P Q D _ hp rfl _ (module_slots_dense ι D) hw
    (fun k r => hw ⟨_,hP k (partition_mem _ r)⟩) ⟨x,hx⟩ hx

include hp hm in
theorem module_amplify_masa (v : E)
    (hc : ∀ x ∈ D, amplifyHom ι (H := H) x ∈ stateCentralizer (amplifiedAlgebra ι M) v)
    (hmax : ∀ x : H →L[ℂ] H, amplifyHom ι (H := H) x ∈ stateCentralizer (amplifiedAlgebra ι M) v →
      x ∈ D.commutant → x ∈ D)
    (hd : ∀ a ∈ amplifiedAlgebra ι M, (∀ (t : ℝ), t ≠ 0 → ∀ x,
      stateEigen (amplifiedAlgebra ι M) v t x → vecForm v (a*x) = vecForm v (x*a)) →
      a ∈ stateCentralizer (amplifiedAlgebra ι M) v)
    (x : H →L[ℂ] H) (hx : x ∈ M) (hy : x ∈ D.commutant) : x ∈ D := by
  obtain ⟨Q,h₁,h₂⟩ := module_amplify_labels ι P D hp hm
  apply (module_amplify_mem ι D x).mp
  apply ambient_masa _ v Q _ h₁ h₂ _ _ hd _ (amplified_mem ι M hx)
  · apply mem_commutant_iff.mpr
    intro b hb
    obtain ⟨a,ha,rfl⟩ := amplified_rep ι D hb
    exact congrArg (amplifyHom ι (H := H)) (mem_commutant_iff.mp hy a ha)
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := amplified_rep ι D hb
    exact hc a ha
  intro b hb hb'
  obtain ⟨a,ha,rfl⟩ := amplified_rep ι M ((stateCentralizer_iff _ _ _).mp hb).1
  apply amplified_mem
  apply hmax a hb
  apply mem_commutant_iff.mpr
  intro z hz
  apply module_amplify_injective ι
  rw [map_mul,map_mul]
  exact mem_commutant_iff.mp hb' _ (amplified_mem ι D hz)
end
end Entropy
