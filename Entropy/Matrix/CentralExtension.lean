import Entropy.Matrix.SubsetCentral
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
set_option maxHeartbeats 900000
variable {K L G : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

theorem central_extension (C : VonNeumannAlgebra K) (η : K)
    (W : G → VonNeumannAlgebra K) (V : Set G)
    (F D : C.toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L))
    (ha : ∀ u ∈ unitary (K →L[ℂ] K), u ∈ C → u ∈ sitesJoin W V →
      ∃ w : ℕ → C.toStarSubalgebra, (∀ n, ‖w n‖ ≤ 1) ∧
      (∀ n, ∃ A : Finset G, ↑A ⊆ V ∧ (w n).val ∈ sitesJoin W A) ∧
      Tendsto (fun n => ‖(u-(w n).val) η‖) atTop (𝓝 0))
    (hl : ∀ (w : ℕ → C.toStarSubalgebra) (u : C.toStarSubalgebra),
      (∀ n, ‖w n‖ ≤ 1) → ‖u‖ ≤ 1 →
      Tendsto (fun n => ‖(u.val-(w n).val) η‖) atTop (𝓝 0) →
      ∀ v, Tendsto (fun n => F (w n) v) atTop (𝓝 (F u v)) ∧
        Tendsto (fun n => D (w n) v) atTop (𝓝 (D u v)))
    (v : L) (h : ∀ a : C.toStarSubalgebra, ∀ A : Finset G, ↑A ⊆ V →
      a.val ∈ sitesJoin W A → F a v = D a v)
    (a : C.toStarSubalgebra) (hv : a.val ∈ sitesJoin W V) : F a v = D a v := by
  let B := C ⊓ sitesJoin W V
  let j : B.toStarSubalgebra →ₗ[ℂ] C.toStarSubalgebra :=
    { toFun := fun x => ⟨x.val,(inf_le_left : B ≤ C) x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hu (u : unitary B.toStarSubalgebra) : F (j u.val) v = D (j u.val) v := by
    have e : u.val.val ∈ unitary (K →L[ℂ] K) :=
      ⟨congrArg (fun x : B.toStarSubalgebra => x.val) u.property.1,
       congrArg (fun x : B.toStarSubalgebra => x.val) u.property.2⟩
    obtain ⟨w,hw,hs,ht⟩ := ha _ e (j u.val).property
      ((inf_le_right : B ≤ sitesJoin W V) u.val.property)
    have hn : ‖j u.val‖ ≤ 1 := by
      change ‖u.val.val‖ ≤ 1
      rcases subsingleton_or_nontrivial (K →L[ℂ] K) with ht'|ht'
      · rw [Subsingleton.elim u.val.val 0,norm_zero]; exact zero_le_one
      exact (CStarRing.norm_of_mem_unitary e).le
    obtain ⟨hf,hd⟩ := hl w (j u.val) hw hn ht v
    refine tendsto_nhds_unique (hf.congr ?_) hd
    intro n
    obtain ⟨A,hA,he⟩ := hs n
    exact h _ A hA he
  let b : B.toStarSubalgebra := ⟨a.val,vn_inf_mem a.property hv⟩
  change F (j b) v = D (j b) v
  obtain ⟨u,c,e,_⟩ := CStarAlgebra.exists_sum_four_unitary b
  rw [e]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,hu]
end
end Entropy
