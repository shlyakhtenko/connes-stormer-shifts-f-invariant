import Entropy.Matrix.ModuleVariationalCover
import Entropy.Matrix.GramUnitary
namespace Entropy
open VonNeumannAlgebra Set WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (A : VonNeumannAlgebra H) (Ω : H) (N : VonNeumannAlgebra F) (ξ : F)
  (θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
  (hs : ∀ a, vecForm ξ (θ a).val = vecForm Ω a.val)

include hs in
theorem module_orbit_unitary :
    ∃ W : vectorOrbit A Ω ≃ₗᵢ[ℂ] vectorOrbit N ξ,
      (W (orbitVector A Ω 1)).val = ξ ∧
      ∀ (a : A.toStarSubalgebra) (v : vectorOrbit A Ω),
        (W ⟨a.val v.val,orbit_invariant Ω a.property v.property⟩).val = (θ a).val (W v).val := by
  have h (a b : A.toStarSubalgebra) :
      ⟪orbitVector A Ω a,orbitVector A Ω b⟫_ℂ =
      ⟪orbitVector N ξ (θ a),orbitVector N ξ (θ b)⟫_ℂ := by
    have e := hs (star a*b)
    rw [map_mul,map_star] at e
    change ⟪ξ,star (θ a).val ((θ b).val ξ)⟫_ℂ = ⟪Ω,star a.val (b.val Ω)⟫_ℂ at e
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at e
    exact e.symm
  obtain ⟨W,hw⟩ := gram_unitary (orbitVector A Ω) (fun a => orbitVector N ξ (θ a))
    (Dense.mono Submodule.subset_span (orbitVector_dense A Ω))
    (Dense.mono Submodule.subset_span (by
      change DenseRange (orbitVector N ξ ∘ θ)
      rw [DenseRange,Set.range_comp,(show Function.Surjective θ from θ.surjective).range_eq,Set.image_univ]
      exact orbitVector_dense N ξ)) h
  refine ⟨W,?_,?_⟩
  · rw [hw,map_one]; rfl
  intro a v
  let f := fun z : vectorOrbit A Ω =>
    (⟨a.val z.val,orbit_invariant Ω a.property z.property⟩ : vectorOrbit A Ω)
  have hf : Continuous f := (a.val.continuous.comp continuous_subtype_val).subtype_mk _
  refine (orbitVector_dense A Ω).induction_on
    (p := fun z => (W (f z)).val = (θ a).val (W z).val) v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  change (W (orbitVector A Ω (a*b))).val = (θ a).val (W (orbitVector A Ω b)).val
  rw [hw,hw,map_mul]
  rfl

include hs in
theorem module_coordinate_embedding {G : Type} [Group G] {C : VonNeumannAlgebra H}
    {T : (H →L[ℂ] H) →ₗ[ℝ] ℝ} {t : ℝ} {U : G →* (H ≃ₗᵢ[ℂ] H)}
    (m : ModuleLabelTrace A.commutant C T (vectorOrbit A Ω).starProjection t U)
    (hf : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)) :
    ∃ n : ℕ, ∃ j : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin (n+1) => F),
      j Ω = oneSlot 0 ξ ∧ (∀ z i, j z i ∈ vectorOrbit N ξ) ∧
      ∀ (a : A.toStarSubalgebra) z i, j (a.val z) i = (θ a).val (j z i) := by
  obtain ⟨W,hw,ha⟩ := module_orbit_unitary A Ω N ξ θ hs
  obtain ⟨n,V,hv,h₀⟩ := module_standard_embedding m hf
  let f : H →ₗ[ℂ] PiLp 2 (fun _ : Fin (n+1) => F) :=
    { toFun := fun z => WithLp.toLp 2 (fun i => (W (V z i)).val)
      map_add' := by
        intro z w
        ext i
        change (W (V (z+w) i)).val = (W (V z i)).val + (W (V w i)).val
        rw [map_add,PiLp.add_apply,map_add]; rfl
      map_smul' := by
        intro c z
        ext i
        change (W (V (c • z) i)).val = c • (W (V z i)).val
        rw [map_smul,PiLp.smul_apply,map_smul]; rfl }
  have hn (z : H) : ‖f z‖ = ‖z‖ := by
    have he : ⟪f z,f z⟫_ℂ = ⟪V z,V z⟫_ℂ := by
      rw [PiLp.inner_apply,PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => W.inner_map_map (V z i) (V z i)
    rw [V.inner_map_map] at he
    have hh : ‖f z‖^2 = ‖z‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),he,norm_sq_eq_re_inner (𝕜 := ℂ)]
    nlinarith [norm_nonneg (f z),norm_nonneg z]
  refine ⟨n,⟨f,hn⟩,?_,fun z i => (W (V z i)).property,?_⟩
  · ext i
    change (W (V Ω i)).val = oneSlot (0 : Fin (n+1)) ξ i
    have he : V Ω = oneSlot 0 (orbitVector A Ω 1) := h₀ (orbitVector A Ω 1)
    rw [he,slot_apply,slot_apply]
    split
    · exact hw
    · rw [map_zero]; rfl
  intro a z i
  have he : V (a.val z) i = ⟨a.val (V z i).val,orbit_invariant Ω a.property (V z i).property⟩ :=
    Subtype.ext (hv _ a.property z i)
  exact (congrArg (fun v => (W v).val) he).trans (ha a (V z i))
end
end Entropy
