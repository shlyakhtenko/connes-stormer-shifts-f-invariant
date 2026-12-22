import Entropy.Matrix.GraphAbsoluteRange
import Entropy.Matrix.TraceStandard

namespace Entropy
open WithLp ClosedSubmodule VonNeumannAlgebra Matrix
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "Ω" => cyclicVector (M := vnData B) ψ

theorem dominated_graph_witness (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c^2 * (ψ (star a * a)).re) :
    ∃ u : ψ.GNS, ∀ x y, toLp 2 (x,y) ∈ relativeTomitaGraph B v ψ → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ := by
  let e : vnData B →ₗ[ℂ] ψ.GNS := {
    toFun a := ψ.gnsStarAlgHom a Ω
    map_add' := fun a b => by rw [map_add]; rfl
    map_smul' := fun r a => by rw [map_smul]; rfl }
  let f : vnData B →ₗ[ℂ] H := {
    toFun a := a.val v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hn (a : vnData B) : ‖f a‖ ≤ c * ‖e a‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ) (e a)]
    change ‖a.val v‖^2 ≤ c^2 * (⟪ψ.gnsStarAlgHom a Ω,ψ.gnsStarAlgHom a Ω⟫_ℂ).re
    rw [cyclic_pair]
    exact hd a
  let T := f.extendOfNorm e
  have ht (a : vnData B) : T (ψ.gnsStarAlgHom a Ω) = a.val v :=
    LinearMap.extendOfNorm_eq (f := f) (e := e) (cyclic_dense (M := vnData B) ψ) ⟨c,hn⟩ a
  refine ⟨ContinuousLinearMap.adjoint T v,fun x y h => ?_⟩
  refine closure_minimal (s := Set.range (relativeTomitaCore B v ψ))
    (t := {z | ⟪v,z.fst⟫_ℝ = ⟪ContinuousLinearMap.adjoint T v,z.snd⟫_ℝ})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) h
  rintro _ ⟨a,rfl⟩
  change ⟪v,a.val v⟫_ℝ =
    ⟪ContinuousLinearMap.adjoint T v,ψ.gnsStarAlgHom (star a) Ω⟫_ℝ
  rw [inner_real_eq_re_inner,inner_real_eq_re_inner,ContinuousLinearMap.adjoint_inner_left,ht]
  change _ = (⟪v,star a.val v⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_real_eq_re_inner, ← inner_real_eq_re_inner, real_inner_comm]

theorem relative_absolute_range
    (S : StandardSubspace (WithLp 2 (H × ψ.GNS))) (hs : S.toClosedSubmodule = relativeTomitaGraph B v ψ)
    (c : ℝ) (hc : 0 ≤ c) (hd : ∀ a : vnData B, ‖a.val v‖^2 ≤ c^2 * (ψ (star a * a)).re) :
    ∃ y, tomitaAbsolute S y = firstColumn v := by
  obtain ⟨u,hu⟩ := dominated_graph_witness B v ψ c hc hd
  have hm : toLp 2 (v,Ω) ∈ relativeTomitaGraph B v ψ := by
    have h := relative_core_mem B v ψ 1
    change toLp 2 (v,ψ.gnsStarAlgHom (star 1) Ω) ∈ relativeTomitaGraph B v ψ at h
    simpa only [star_one, map_one, ContinuousLinearMap.one_apply] using h
  exact graph_absolute_range S (by rw [hs]; exact fun _ _ => relative_graph_rotate B v ψ)
    v Ω u (hs.symm ▸ hm) (by rw [hs]; exact hu)

theorem trace_absolute_range {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : Matrix ι ι ℂ)
    (hz : ∀ i j, (star z * z) i j = siteTrace ι (single i j 1))
    (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
    (hs : ∀ a ∈ B, a v = 0 → a = 0) :
    ∃ y, tomitaAbsolute (traceStandard f v B z hz hc hs) y = firstColumn v := by
  refine relative_absolute_range B v (productPositive f v B z) _ rfl (Fintype.card ι)
    (by positivity) ?_
  intro a
  change _ ≤ _ * (productForm f v z (star a.val * a.val)).re
  rw [trace_energy_form f v z hz, Complex.ofReal_re]
  exact trace_dominates f v a.val
end
end Entropy
