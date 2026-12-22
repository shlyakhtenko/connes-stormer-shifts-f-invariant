import Entropy.Matrix.FiniteGNSColumns
import Entropy.Matrix.FiniteOrbit

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "Ω" => cyclicVector (M := vnData B) ψ
local notation "E" => PiLp 2 (fun _ : ι => H)
variable (w : ι → H)


omit [Fintype ι] in
theorem relative_column_test (T : ψ.GNS →L[ℂ] E)
    (ht : ∀ (a : vnData B) i, T (ψ.gnsStarAlgHom a Ω) i = a.val (w i))
    (x : H) (y : ψ.GNS) (h : toLp 2 (x,y) ∈ relativeTomitaGraph B v ψ)
    (b : B.commutant.toStarSubalgebra) (i : ι) :
    ⟪b.val x,w i⟫_ℂ = ⟪b.val v,T y i⟫_ℂ := by
  refine closure_minimal (s := Set.range (relativeTomitaCore B v ψ))
    (t := {z | ⟪b.val z.fst,w i⟫_ℂ = ⟪b.val v,T z.snd i⟫_ℂ})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) h
  rintro _ ⟨a,rfl⟩
  change ⟪b.val (a.val v),w i⟫_ℂ = ⟪b.val v,T (ψ.gnsStarAlgHom (star a) Ω) i⟫_ℂ
  have he := mem_commutant_iff.mp b.property a.val a.property
  rw [ht, ← ContinuousLinearMap.mul_apply, ← he, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  rfl

theorem relative_vertical_zero
    (hs : ∀ a ∈ B, a v = 0 → a = 0)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    (y : ψ.GNS) (h : toLp 2 (0,y) ∈ relativeTomitaGraph B v ψ) : y = 0 := by
  obtain ⟨T,hn,ht⟩ := finite_gns_columns B ψ w hw
  have hz : T y = 0 := by
    ext i
    apply ext_inner_left ℂ
    exact fun u => (separating_opposite_cyclic B v hs).induction_on
      (p := fun x => ⟪x,T y i⟫_ℂ = ⟪x,(0:H)⟫_ℂ) u
      (isClosed_eq (by fun_prop) (by fun_prop))
      (fun b => by simpa using (relative_column_test B v ψ w T ht 0 y h b i).symm)
  exact norm_eq_zero.mp (by rw [← hn, hz, norm_zero])
end
end Entropy
