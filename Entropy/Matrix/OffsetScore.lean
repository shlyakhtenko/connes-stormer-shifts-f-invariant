import Entropy.Matrix.OffsetRate
namespace Entropy
open Filter Topology FreeGroup Finset Matrix
noncomputable section
set_option maxHeartbeats 2200000
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H) (α : Γ →* (M ≃⋆ₐ[ℂ] M))
  (hp : ∀ g a b, p.form (α g a) (α g b) = p.form a b)

def lineScores : Set ℝ :=
  {r | ∃ (J : D → Type) (_ : ∀ B, Fintype (J B)) (_ : ∀ B, DecidableEq (J B))
      (_ : ∀ B, Nonempty (J B)) (_ : Subsingleton (J ∅)) (v : ChannelFamily M J),
    (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧ r = lineScore p v}

variable {T : AlgebraData} (S : TensorSystem Γ T) (φ : Channel T M)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (w : Channel (fullMatrix I) S.base.toAlgebraData)
  (q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A I))
  (hq : ∀ A i j, S.incl A ((q A).project (single i j 1)) =
    tensorWord (localUnits S.site S.commute w) i j)

include hp hq in
theorem offset_scores (he : ∀ g x, φ (S.shift g x) = α g (φ x)) :
    ∃ z : GeneratorChart S φ α, ∀ n : ℕ, 0 < n → ∃ r ∈ lineScores p α,
      (f (lineEntropy p z.family)).toReal -
        (offsetEntropy n + lineTests p z.family (lineBlock n) / n) ≤ r := by
  letI em (J : Type) : Subsingleton (Config (∅ : D) J) :=
    ⟨fun _ _ => funext fun i => False.elim (notMem_empty _ i.property)⟩
  let inc := fun A => (homChannel (A := (S.block A).toAlgebraData) (B := T)
    (S.incl A)).comp (q A).project
  let s := localUnits S.site S.commute w
  have hi : ∀ A i j, inc A (single i j 1) = tensorWord s i j := hq
  let b := tensorFamily s inc hi φ
  have ht (g) : Translates b (Equiv.mulLeft g) (α g) := by
    intro A
    refine ⟨mapConfig (Equiv.mulLeft g) A,?_⟩
    exact tensorFamily_shift s (Equiv.mulLeft g) (S.shift g)
      (fun a i j => (S.shifted g a _).symm) inc hi φ (α g) (he g) A
  have hr (A) : b.ch A = projectedRestriction S q φ A := by
    apply channel_ext
    intro x
    rfl
  let z : GeneratorChart S φ α := ⟨fun A => Config A I,q,b,hr,ht⟩
  refine ⟨z,?_⟩
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨v,hv,h,hc⟩ := offset_one_tests p S φ α z n he
  refine ⟨lineScore p v,⟨_,_,_,inferInstance,inferInstance,v,hv,rfl⟩,sub_le_sub ?_ hc⟩
  obtain ⟨_,hia,_,ha⟩ := line_marginal p α hp b ht
  obtain ⟨_,_,_,hb⟩ := line_marginal p α hp v hv
  exact offset_rate_ge (n := n) hia ha hb
    (offset_entropy S (q (lineBlock n)).project s (hq _) (fun g a i k => (S.shifted g a _).symm)
      φ v h p b (fun A x y => congrArg φ (hi A x y)))
end
end Entropy
