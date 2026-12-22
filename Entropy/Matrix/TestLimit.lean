import Entropy.Matrix.Kraus
import Mathlib.Topology.Order.MonotoneConvergence

namespace Entropy
open Filter Topology Matrix
open scoped Kronecker
noncomputable section
variable {ι β κ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ]

theorem joint_trace_ext {ρ σ : Density (ι × β)}
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix β β ℂ),
      (ρ.matrix * (X ⊗ₖ Y)).trace = (σ.matrix * (X ⊗ₖ Y)).trace) : ρ = σ := by
  apply density_ext
  ext ⟨i,j⟩ ⟨k,l⟩
  have he := h (single k i 1) (single l j 1)
  rw [single_kronecker_single,mul_one,trace_mul_single,trace_mul_single] at he
  simpa using he

theorem processed_bound [Nonempty ι] [Nonempty β] [Nonempty κ]
    (v : MatrixChannel β κ) (μ : Density (ι × κ)) (ν : Density (ι × β))
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix β β ℂ),
        (ν.matrix * (X ⊗ₖ Y)).trace = (μ.matrix * (X ⊗ₖ v Y)).trace) :
    conditionalEntropy μ ≤ conditionalEntropy ν := by
  obtain ⟨σ,he,_,hle⟩ := conditional_processing v μ
  rwa [joint_trace_ext (ρ := ν) (σ := σ) (fun X Y => (h X Y).trans (he X Y).symm)]

variable {D : Type*} {F : D → ℝ}

/-- Tests may have different finite dimensions. The approximating net need
not be cofinal in the directed family of finite sites. -/
def ApproximatedTest (F : D → ℝ) (ρ : Density (ι × β)) : Prop :=
  ∃ (I : Type) (l : Filter I) (ν : I → Density (ι × β)), l.NeBot ∧
    (∀ i j, Tendsto (fun k => (ν k).matrix i j) l (𝓝 (ρ.matrix i j))) ∧
    ∀ k, ∃ d, F d ≤ conditionalEntropy (ν k)

theorem approximated_by_channels [Nonempty ι] [Nonempty β]
    {I : Type} {l : Filter I} [l.NeBot] {γ : I → Type}
    [∀ k, Fintype (γ k)] [∀ k, DecidableEq (γ k)] [∀ k, Nonempty (γ k)]
    (ρ : Density (ι × β)) (μ : ∀ k, Density (ι × γ k))
    (v : ∀ k, MatrixChannel β (γ k)) (d : I → D)
    (hd : ∀ k, F (d k) = conditionalEntropy (μ k))
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix β β ℂ),
      Tendsto (fun k => ((μ k).matrix * (X ⊗ₖ v k Y)).trace) l
        (𝓝 ((ρ.matrix * (X ⊗ₖ Y)).trace))) :
    ApproximatedTest F ρ := by
  choose ν he _ha hle using fun k => conditional_processing (v k) (μ k)
  refine ⟨I,l,ν,‹l.NeBot›,?_,fun k => ⟨d k,(hd k).le.trans (hle k)⟩⟩
  rintro ⟨i,j⟩ ⟨a,b⟩
  have ht := h (single a i 1) (single b j 1)
  simp_rw [← he] at ht
  simpa [single_kronecker_single,trace_mul_single] using ht

theorem limit_of_tests [Preorder D] [Nonempty D] {S : Set ℝ} (ha : Antitone F) (hb : BddBelow S)
    (hs : ∀ d, F d ∈ S)
    (ht : ∀ x ∈ S, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (ρ : Density (α × γ)),
      conditionalEntropy ρ = x ∧ ApproximatedTest F ρ) :
    Tendsto F atTop (𝓝 (sInf S)) := by
  have hsub : Set.range F ⊆ S := by rintro _ ⟨d,rfl⟩; exact hs d
  have hbd := hb.mono hsub
  have he : (⨅ d, F d) = sInf S := by
    apply le_antisymm
    · apply le_csInf (Set.range_nonempty F |>.mono hsub)
      intro x hx
      obtain ⟨α,fa,da,γ,fg,dg,ρ,rfl,I,l,ν,hn,hlim,hle⟩ := ht x hx
      apply ge_of_tendsto (conditional_tendsto (ρ := ν) (σ := ρ) hlim)
      exact Eventually.of_forall fun k => by
        obtain ⟨d,hd⟩ := hle k
        exact (ciInf_le hbd d).trans hd
    · exact le_ciInf fun d => csInf_le hb (hs d)
  rw [← he]
  exact tendsto_atTop_ciInf ha hbd

end
end Entropy
