import Entropy.Matrix.TraceReference

namespace Entropy
open WithLp ClosedSubmodule Matrix Filter VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder Topology Kronecker
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] vpGroup vpSpace
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [Fintype I] [DecidableEq I] [Nonempty I]
  (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (B : VonNeumannAlgebra H)
  (z : Matrix I I ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace I (single i j 1))
  (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v))
  (hs : ∀ a ∈ B, a v = 0 → a = 0)



variable {A L : VonNeumannAlgebra H}
local notation "ψ" => productPositive f v B z
local notation "Ω" => cyclicVector (M := vnData B) ψ

include hz in
omit [Nontrivial H] in
theorem site_reference_scalar (hf : representsFactor A f) (h : A ≤ L.commutant)
    (x : vnData B) (hx : x.val ∈ L) :
    ⟪Ω,(ψ).gnsStarAlgHom x Ω⟫_ℂ = ⟪v,x.val v⟫_ℂ := by
  have he := cyclic_pair (M := vnData B) ψ 1 x
  rw [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] at he
  rw [he]
  change productForm f v z x.val = vecForm v x.val
  simpa only [map_one,one_mul,trace_one_site] using
    product_factorizes f hf h v z (siteTrace I) hz 1 x.val hx

include hz in
omit [Nontrivial H] in
theorem site_reference_rate_iff (hf : representsFactor A f) (h : A ≤ L.commutant)
    (X : ℝ → vnData B) (hx : ∀ t, (X t).val ∈ L) (d : ℝ) :
    phaseRate Ω (fun t => (ψ).gnsStarAlgHom (X t)) d ↔ phaseRate v (fun t => (X t).val) d := by
  have h₀ := site_reference_scalar f v B z hz hf h 1 L.one_mem
  rw [map_one,ContinuousLinearMap.one_apply] at h₀
  change ⟪Ω,Ω⟫_ℂ = ⟪v,v⟫_ℂ at h₀
  unfold phaseRate
  simp only [h₀,site_reference_scalar f v B z hz hf h _ (hx _)]

variable [Fintype J] [DecidableEq J] [Nonempty J] {N C : VonNeumannAlgebra H}
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))

theorem trace_quotient_reference_rate (hf : representsFactor A f)
    (hj : representsFactor (A ⊔ N) j) (hv : ‖v‖ = 1) (h : A ≤ N.commutant)
    (hm : A ⊔ N ≤ C.commutant)
    (a : Matrix I I ℂ) (w : Matrix (I × J) (I × J) ℂ)
    (ha : ∀ i k, (star a * a) i k = siteTrace I (single i k 1))
    (hw : ∀ i k, (star w * w) i k = siteTrace (I × J) (single i k 1))
    (hc : DenseRange (fun b : (A ⊔ N ⊔ C).toStarSubalgebra => b.val v))
    (hs : ∀ b ∈ A ⊔ N ⊔ C, b v = 0 → b = 0) :
    let M := A ⊔ N ⊔ C
    let U := tracePhase j v M w hw hc hs
    let V := tracePhase f v (A ⊔ (N ⊔ C)) a ha (by rwa [← sup_assoc]) (by rwa [← sup_assoc])
    let φ := productPositive f v M a
    ∃ X : ℝ → vnData M, (∀ t, (X t).val = phaseQuotient U V t) ∧
      (∀ t, (X t).val ∈ N ⊔ C) ∧
      phaseRate (cyclicVector (M := vnData M) φ) (fun t => φ.gnsStarAlgHom (X t))
        (siteDivergence j v M - siteDivergence f v (A ⊔ (N ⊔ C))) := by
  intro M U V φ
  have h₁ : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hm)))
  have h₂ : N ⊔ C ≤ M := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have he (t : ℝ) : phaseQuotient U V t ∈ N ⊔ C :=
    trace_quotient_mem f v j hf hj h hm a w ha hw hc hs t
  let X : ℝ → vnData M := fun t => ⟨_,h₂ (he t)⟩
  refine ⟨X,fun _ => rfl,he,(site_reference_rate_iff f v M a ha hf h₁ X he _).mpr ?_⟩
  have hc' : DenseRange (fun b : (A ⊔ (N ⊔ C)).toStarSubalgebra => b.val v) := by rwa [← sup_assoc]
  have hs' : ∀ b ∈ A ⊔ (N ⊔ C), b v = 0 → b = 0 := by rwa [← sup_assoc]
  exact phase_rate_quotient v U V (trace_phase_unitary j v _ w hw hc hs)
    (trace_phase_unitary f v _ a ha hc' hs') (trace_phase_rate j v w hj hv hm hw hc hs)
    (trace_phase_rate f v a hf hv h₁ ha hc' hs')
end
end Entropy
