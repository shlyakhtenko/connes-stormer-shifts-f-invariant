import Entropy.Channel.Schwarz
import Entropy.Matrix.Reference
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Entropy
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

abbrev fullMatrix (ι : Type) [Fintype ι] [DecidableEq ι] : AlgebraData where
  carrier := Matrix ι ι ℂ
  algebra := {}
  order := inferInstance
  starOrder := inferInstance

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev MatrixChannel (κ ι : Type) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :=
  Channel (fullMatrix κ) (fullMatrix ι)

def Pulls (φ : MatrixChannel κ ι) (ρ : Density ι) (η : Density κ) : Prop :=
  ∀ X : Matrix κ κ ℂ, (ρ.matrix * (φ X : Matrix ι ι ℂ)).trace = (η.matrix * X).trace

theorem trace_mono (ρ : Density ι) {X Y : Matrix ι ι ℂ} (h : X ≤ Y) :
    (ρ.matrix * X).trace.re ≤ (ρ.matrix * Y).trace.re := by
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ρ.positive.nonneg
  have he := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same Z).trace_nonneg
  rw [trace_mul_cycle,← star_eq_conjTranspose,← hZ,mul_sub,trace_sub] at he
  exact sub_nonneg.mp (Complex.nonneg_iff.mp he).1

variable {φ : MatrixChannel κ ι} {ρ σ : Density ι} {η ξ : Density κ}

theorem source_pull (h : Pulls φ ρ η) (X : Matrix κ κ ℂ) :
    sourceTerm ρ (φ X) = sourceTerm η X := by
  have he : (φ (Xᴴ) : Matrix ι ι ℂ) = (φ X : Matrix ι ι ℂ)ᴴ := channel_star φ X
  unfold sourceTerm
  rw [← he,trace_mul_comm,h,trace_mul_comm]

theorem square_pull (h : Pulls φ ρ η) (X : Matrix κ κ ℂ) :
    ((φ X : Matrix ι ι ℂ) * ρ.matrix * (φ X : Matrix ι ι ℂ)ᴴ).trace.re ≤
    (X * η.matrix * Xᴴ).trace.re := by
  have hs : (φ X : Matrix ι ι ℂ)ᴴ * (φ X : Matrix ι ι ℂ) ≤
      (φ (Xᴴ * X) : Matrix ι ι ℂ) := channel_schwarz φ X
  have hh := trace_mono ρ hs
  rw [h] at hh
  rw [trace_mul_cycle,trace_mul_comm,trace_mul_cycle X,trace_mul_comm (Xᴴ * X)]
  exact hh

theorem energy_pull (h : Pulls φ ρ η) (k : Pulls φ σ ξ) {t : ℝ} (ht : 0 ≤ t)
    (X : Matrix κ κ ℂ) : energy ρ σ t (φ X) (φ X) ≤ energy η ξ t X X := by
  have he : (φ (Xᴴ) : Matrix ι ι ℂ) = (φ X : Matrix ι ι ℂ)ᴴ := channel_star φ X
  have hh := square_pull k Xᴴ
  rw [he,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hh
  exact add_le_add hh (mul_le_mul_of_nonneg_left (square_pull h X) ht)

theorem channel_resolvent (h : Pulls φ ρ η) (k : Pulls φ σ ξ) {t : ℝ} (ht : 0 < t) :
    resolventValue η ξ t ≤ resolventValue ρ σ t := by
  let X := optimizer η ξ t
  have hx : Solves η ξ t X := optimizer_solves η ξ ht
  have he := energy_pull h k ht.le X
  rw [energy_solution hx] at he
  have hm := trial_max ht.le (optimizer_solves ρ σ ht) (φ X)
  rw [trial,source_pull h] at hm
  change sourceTerm η X ≤ sourceTerm ρ (optimizer ρ σ t)
  linarith

theorem channel_relative (h : Pulls φ ρ η) (k : Pulls φ σ ξ)
    (hs : Supported ρ σ) (hm : Supported η ξ) :
    relEntropy η ξ ≤ relEntropy ρ σ :=
  relative_of_resolvent (channel_resolvent h k) hs hm

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem channel_information {Φ : MatrixChannel (α × β) (ι × κ)}
    {μ : Density (ι × κ)} {ν : Density (α × β)} (h : Pulls Φ μ ν)
    (k : Pulls Φ (reference μ) (reference ν)) : mutualInfo ν ≤ mutualInfo μ := by
  rw [← relative_reference,← relative_reference]
  exact channel_relative h k (reference_supported _) (reference_supported _)

open scoped Kronecker

def ActsLocally (Φ : MatrixChannel (α × β) (ι × κ))
    (u : MatrixChannel α ι) (v : MatrixChannel β κ) : Prop :=
  ∀ (X : Matrix α α ℂ) (Y : Matrix β β ℂ), Φ (X ⊗ₖ Y) = u X ⊗ₖ v Y

variable {Φ : MatrixChannel (α × β) (ι × κ)}
  {u : MatrixChannel α ι} {v : MatrixChannel β κ}
  {μ : Density (ι × κ)} {ν : Density (α × β)}

theorem pull_marginalA (h : Pulls Φ μ ν) (hl : ActsLocally Φ u v) :
    Pulls u (marginalA μ) (marginalA ν) := by
  intro X
  have he : v 1 = 1 := v.unital
  have hh := h (X ⊗ₖ (1 : Matrix β β ℂ))
  rw [hl,he,trace_localA,trace_localA] at hh
  exact hh

theorem pull_marginalB (h : Pulls Φ μ ν) (hl : ActsLocally Φ u v) :
    Pulls v (marginalB μ) (marginalB ν) := by
  intro Y
  have he : u 1 = 1 := u.unital
  have hh := h ((1 : Matrix α α ℂ) ⊗ₖ Y)
  rw [hl,he,trace_localB,trace_localB] at hh
  exact hh

theorem pull_reference (h : Pulls Φ μ ν) (hl : ActsLocally Φ u v) :
    Pulls Φ (reference μ) (reference ν) := by
  have ht (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
      ((reference μ).matrix * Φ (X ⊗ₖ Y)).trace =
        ((reference ν).matrix * (X ⊗ₖ Y)).trace := by
    rw [hl]
    simp only [reference,productDensity,← mul_kronecker_mul,trace_kronecker]
    exact congrArg₂ (· * ·) (pull_marginalA h hl X) (pull_marginalB h hl Y)
  intro Z
  induction Z using Matrix.induction_on' with
  | h_zero =>
    have he : Φ 0 = 0 := map_zero Φ.cp
    rw [he,mul_zero,mul_zero,trace_zero,trace_zero]
  | h_add X Y hx hy =>
    have he : Φ (X+Y) = Φ X + Φ Y := map_add Φ.cp _ _
    rw [he,mul_add,mul_add,trace_add,trace_add,hx,hy]
  | h_std_basis i j z =>
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    simpa only [single_kronecker_single,mul_one] using ht (single a c z) (single b d 1)

theorem data_processing (h : Pulls Φ μ ν) (hl : ActsLocally Φ u v) :
    mutualInfo ν ≤ mutualInfo μ :=
  channel_information h (pull_reference h hl)

end
end Entropy
