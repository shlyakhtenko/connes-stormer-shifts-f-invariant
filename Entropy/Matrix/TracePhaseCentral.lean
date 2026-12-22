import Entropy.Matrix.RelativeSymmetry

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => relativeTomitaGraph B v ψ
local notation "P" => modularContraction B v ψ

variable [Nontrivial H]
theorem column_phase_commute (W : StandardSubspace (WithLp 2 (H × ψ.GNS)))
    (hw : W.toClosedSubmodule = G) (u : H →L[ℂ] H) (h : Commute u P) (t : ℝ) :
    Commute u (columnPhase W t) := by
  have hg : conjugateGraph W.toClosedSubmodule := by
    rw [hw]
    exact fun _ _ => relative_graph_rotate B v ψ
  let J : WithLp 2 (H × ψ.GNS) →L[ℂ] WithLp 2 (H × ψ.GNS) :=
    firstColumn.comp (u.comp (fstL 2 ℂ H ψ.GNS))
  have he (x : H) : tomitaOffset W (firstColumn x) = firstColumn (P x + P x - x) :=
    relative_offset_first B v ψ W hw x
  have hj (x : WithLp 2 (H × ψ.GNS)) : tomitaOffset W (J x) = J (tomitaOffset W x) := by
    have hh := graph_column_offset W hg x
    change tomitaOffset W (firstColumn x.fst) = firstColumn (tomitaOffset W x).fst at hh
    rw [he] at hh
    have hx : P x.fst + P x.fst - x.fst = (tomitaOffset W x).fst :=
      congrArg (fun z : WithLp 2 (H × ψ.GNS) => z.fst) hh
    have hu : u (P x.fst) = P (u x.fst) := congrArg (fun z : H →L[ℂ] H => z x.fst) h.eq
    change tomitaOffset W (firstColumn (u x.fst)) = firstColumn (u (tomitaOffset W x).fst)
    rw [he, ← hx, map_sub u, map_add u, hu]
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun z : WithLp 2 (H × ψ.GNS) => z.fst)
    (modular_phase_intertwine W W J hj t (firstColumn x)).symm

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) {A C : VonNeumannAlgebra H}
    (hf : representsFactor A f) (hm : A ≤ C.commutant)

include hf hm in
omit [Nontrivial H] [Nonempty I] in
theorem site_trace_central (ρ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (hp : ∀ X, ∀ y ∈ C, ρ (f X * y) = siteTrace I X * vecForm v y)
    (x : H →L[ℂ] H) (hx : x ∈ A) (b : H →L[ℂ] H) (hb : b ∈ A ⊔ C) :
    ρ (x*b) = ρ (b*x) := by
  obtain ⟨X,rfl⟩ := (hf x).mp hx
  refine product_unique f hf hm (ρ.comp (LinearMap.mul ℂ _ (f X)))
    (ρ.comp ((LinearMap.mul ℂ _).flip (f X))) ?_ b hb
  intro i k y hy
  change ρ (f X * (f (single i k 1) * y)) = ρ ((f (single i k 1) * y) * f X)
  rw [← mul_assoc, mul_assoc (f (single i k 1)), mem_commutant_iff.mp (hm hx) _ hy,
    ← mul_assoc, ← map_mul, ← map_mul, hp _ _ hy, hp _ _ hy]
  simp only [siteTrace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_mul_comm X]

include hf hm in
theorem trace_phase_commutant (z : Matrix I I ℂ)
    (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
    (hc : DenseRange (fun a : (A ⊔ C).toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ A ⊔ C, a v = 0 → a = 0) (t : ℝ) :
    tracePhase f v (A ⊔ C) z hz hc hs t ∈ A.commutant := by
  let ρ := productPositive f v (A ⊔ C) z
  refine commute_of_unitaries A _ fun x hx hu =>
    column_phase_commute (A ⊔ C) v ρ (traceStandard f v _ z hz hc hs) rfl x
      (relative_contraction_commute (A ⊔ C) v ρ ⟨x,(show A ≤ A ⊔ C from le_sup_left) hx⟩ hu ?_) t
  intro a
  change productForm f v z (x * a.val * star x) = productForm f v z a.val
  rw [mul_assoc, site_trace_central v f hf hm _ (product_factorizes f hf hm v z (siteTrace I) hz)
    x hx _ ((A ⊔ C).mul_mem a.property ((A ⊔ C).toStarSubalgebra.star_mem' ((show A ≤ A ⊔ C from le_sup_left) hx))),
    mul_assoc, hu.1, mul_one]
end
end Entropy
