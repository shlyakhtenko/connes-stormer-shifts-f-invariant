import Entropy.Matrix.ModuleVariationalUpper
import Entropy.Matrix.OrbitComplement
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {H ι I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq ι] [Fintype I] [DecidableEq I]
  {A : VonNeumannAlgebra H} (m : ModularModel (vnData A) H)
  {M : AlgebraData} (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)
  (β : FreeGroup ι →* (operatorData H ≃⋆ₐ[ℂ] operatorData H))

def moduleMirror : M →* operatorData H where
  toFun a := mirror m (ρ a)
  map_mul' a b := by rw [map_mul,mirror_mul]; rfl
  map_one' := by
    rw [map_one]
    change mirror m 1 = 1
    ext v
    rw [mirror_apply,ContinuousLinearMap.one_apply,m.invol]; rfl

theorem module_mirror_word
    (he : ∀ g a, β g (moduleMirror m ρ a) = moduleMirror m ρ (α g a)) :
    ∃ Q : OrbitPartition β I, ∀ B i,
      projectionAtom (orbitBlock β Q B) i = mirror m (ρ (orbitWord α P B i)) := by
  let r := moduleMirror m ρ
  have h0 : r 0 = 0 := by
    change mirror m (ρ 0) = 0
    rw [map_zero]
    ext v
    simp [mirror_apply]
  have hadd (x y : M) : r (x+y) = r x + r y := by
    change mirror m (ρ (x+y)) = mirror m (ρ x) + mirror m (ρ y)
    ext v
    simp [mirror_apply]
  let f : M →+ operatorData H := ⟨⟨r,h0⟩,hadd⟩
  let Q : OrbitPartition β I := {
    atom := fun i => r (P.atom i)
    total := by
      change ∑ i, f (P.atom i) = 1
      rw [← map_sum,P.total]
      exact map_one r
    ortho := by
      intro i k
      rw [← map_mul,P.ortho]
      split
      · rfl
      · exact h0
    adj := by
      intro i
      change star (mirror m (ρ (P.atom i))) = mirror m (ρ (P.atom i))
      rw [← mirror_star,← map_star,P.adj]
    compatible := by
      intro g h i k
      change Commute (β g (moduleMirror m ρ (P.atom i))) (β h (moduleMirror m ρ (P.atom k)))
      rw [he,he]
      exact (P.compatible g h i k).map r }
  refine ⟨Q,fun B i => ?_⟩
  change orbitWord β Q B i = r (orbitWord α P B i)
  unfold orbitWord tensorWord
  rw [Finset.map_noncommProd]
  apply Finset.noncommProd_congr rfl
  intro g hg
  rw [wordEntry,wordEntry,dif_pos hg,dif_pos hg]
  exact he _ _

theorem module_orbit_stability (Q : OrbitPartition β I)
    (C : VonNeumannAlgebra H)
    (hc : sSup (range (fun B => partitionAlgebra (orbitBlock β Q B))) = C) :
    ∀ g (x : H →L[ℂ] H), x ∈ C ↔ moduleOperator (β g x) ∈ C := by
  have step (g) (x : H →L[ℂ] H) (hx : x ∈ C) : moduleOperator (β g x) ∈ C := by
    rw [← commutant_commutant C,mem_commutant_iff]
    intro y hy
    have hh : moduleOperator ((β g).symm y) ∈ C.commutant := by
      apply (partition_commutant _ C hc _).mpr
      intro B i
      obtain ⟨e,he⟩ := orbit_translates β Q g B
      have ha := he i i
      change labelChannel (orbitBlock β Q _) _ = β g (labelChannel (orbitBlock β Q B) _) at ha
      rw [label_single,label_single,if_pos rfl,if_pos rfl] at ha
      change (orbitBlock β Q B).atom i * (β g).symm y =
        (β g).symm y * (orbitBlock β Q B).atom i
      apply (show Function.Injective (β g) from (β g).injective)
      rw [map_mul,map_mul,StarAlgEquiv.apply_symm_apply,← ha]
      exact (partition_commutant _ C hc _).mp hy _ _
    have ht := mem_commutant_iff.mp hh x hx
    let a : operatorData H := x
    change a * (β g).symm y = (β g).symm y * a at ht
    have hk := congrArg (β g) ht
    rw [map_mul,map_mul,StarAlgEquiv.apply_symm_apply] at hk
    exact hk.symm
  intro g x
  refine ⟨step g x,fun h => ?_⟩
  have h' := step g⁻¹ _ h
  change moduleOperator ((β g⁻¹ * β g) x) ∈ C at h'
  rw [← map_mul,inv_mul_cancel,map_one] at h'
  exact h'
end
end Entropy
