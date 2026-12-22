import Entropy.Matrix.ModuleVariationalTransport
namespace Entropy
open Matrix VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 220000
variable {H F ι I K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] {T : AlgebraData} [Nontrivial T]
local notation "G" => FreeGroup ι

/-- The dimension bound for a stationary coupling with the product centralizer. -/
theorem module_coupling_upper (hr : 1 ≤ Fintype.card ι)
    (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (π : T →⋆ₐ[ℂ] (F →L[ℂ] F)) (ξ : F) (σ : Density I)
    (hs : eigenSpanState (normalClosure π) ξ)
    (hp : ∀ A (i k : Config A I),
      vecForm ξ (π (tensorWord (localUnits S.site S.commute (baseHom S b)) k i)) =
        powerEntry σ i k)
    (V : G →* (F ≃ₗᵢ[ℂ] F)) (hv : ∀ g, V g ξ = ξ)
    (hw : ∀ g a z, π (S.shift g a) (V g z) = V g (π a z))
    (A : VonNeumannAlgebra H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer (normalClosure π) ξ).toStarSubalgebra)
    (hθ : ∀ a, vecForm ξ (θ a).val = vecForm Ω a.val)
    (U : G →* (H ≃ₗᵢ[ℂ] H))
    (ha : ∀ g (a : A.toStarSubalgebra), ∃ c : A.toStarSubalgebra,
      U g (a.val Ω) = c.val Ω ∧ V g ((θ a).val ξ) = (θ c).val ξ)
    (β : G →* (operatorData H ≃⋆ₐ[ℂ] operatorData H))
    (hu : ∀ g a, moduleOperator (β g a) Ω = U g (moduleOperator a Ω))
    (P : OrbitPartition β K)
    (C : VonNeumannAlgebra H)
    (hc : sSup (range (fun k => partitionAlgebra (orbitBlock β P k))) = C)
    (hf : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (τ : (H →L[ℂ] H) →ₗ[ℝ] ℝ) (t : ℝ)
    (hn : ∀ z ∈ A.commutant, τ ((vectorOrbit A Ω).starProjection * z) = (vecForm Ω z).re)
    (m : ModuleLabelTrace A.commutant C τ (vectorOrbit A Ω).starProjection t U) :
    let p := fun B => spectralSum (branchMass (orbitBlock β P B) Ω)
    ∃ d, (∀ B, HasLabelEntropy A Ω (orbitBlock β P B) (d B)) ∧
      f p - f d = f p + ((((Fintype.card ι : ℝ)-1)*Real.log t : ℝ) : EReal) ∧
      f p - f d ≤ (vonEntropy σ : EReal) := by
  let B := representationCommutant π
  have hd : eigenSpanState B ξ := by
    have h := (module_eigen_dual _ _ hs).1
    rwa [normalClosure,commutant_commutant] at h
  have hm : Monotone (fun k => partitionAlgebra (orbitBlock β P k)) :=
    left_refines (M := operatorData H) (StarAlgHom.id ℂ (H →L[ℂ] H)) β P
  obtain ⟨n,j,hj,_,hmem,hact,hinc,hcomp,Q,hq,hmono,hmas⟩ :=
    module_centralizer_lift A Ω B ξ hd θ hθ m hf (orbitBlock β P) hc hm
  have he (g : G) (z : H) : j (U g z) 0 = V g (j z 0) := by
    apply module_first_equivariant A Ω _ ξ θ j 0 hj hmem hact (U g) (V g) _ _ z
    · intro a
      obtain ⟨c,h₁,h₂⟩ := ha g⁻¹ a
      refine ⟨c,?_,?_⟩
      · rw [← h₁]
        change (U g * U g⁻¹) _ = _
        rw [← map_mul,mul_inv_cancel,map_one]; rfl
      rw [← h₂]
      change (V g * V g⁻¹) _ = _
      rw [← map_mul,mul_inv_cancel,map_one]; rfl
    intro a
    obtain ⟨c,rfl⟩ := (show Function.Surjective θ from θ.surjective) a
    obtain ⟨d,_,e⟩ := ha g c
    rw [e]
    exact orbit_invariant _ (θ d).property (orbit_self _ _)
  let L := moduleSpan B j
  letI : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let u := cornerEmbedding L j (module_span_mem B j)
  have hz : ‖u Ω‖ = 1 := (u.norm_map Ω).trans hΩ
  letI : Nontrivial L := ⟨⟨u Ω,0,fun h => by rw [h,norm_zero] at hz; exact zero_ne_one hz⟩⟩
  obtain ⟨ρ,hρ,hstat,hstate⟩ := module_transport_law S π ξ Ω U V hv hw β hu B rfl j 0 hj he
  let W := leftSites S ρ
  let N := sSup (range (fun k => partitionAlgebra (Q k)))
  have hfull : sitesJoin W univ = frameAction B (cornerSlot L) := (sites_full S ρ).trans hρ
  have hmax : N = (N ⊔ sitesJoin W univ).commutant := by rw [hfull]; exact hmas
  have hcomm (k) : normalClosure ρ ≤ (partitionAlgebra (Q k)).commutant := by
    rw [← sites_full S ρ]
    exact (vn_commute_flip (complementary_commutes W N N hmax)).trans
      (vn_commute_mono (show partitionAlgebra (Q k) ≤ N from le_sSup (mem_range_self k)))
  obtain ⟨D,hD,hI,hJ,hM,hF⟩ := module_tensor_law S b ρ u Ω hz β P hstat Q
    (fun k i => hq k i Ω) hcomm σ (fun k i l => (hstate _).trans (hp k i l))
  have htr (x) (hx : x ∈ A) (y) (hy : y ∈ A) : vecForm Ω (x*y) = vecForm Ω (y*x) := by
    let a : A.toStarSubalgebra := ⟨x,hx⟩
    let c : A.toStarSubalgebra := ⟨y,hy⟩
    change vecForm Ω (a*c).val = vecForm Ω (c*a).val
    rw [← hθ,← hθ,map_mul,map_mul]
    exact ((stateCentralizer_iff _ _ _).mp (θ a).property).2 _
      ((stateCentralizer_iff _ _ _).mp (θ c).property).1
  exact module_lift_bound hr A Ω hΩ (orbitBlock β P) C hm hc τ t U htr hn m u Q
    (fun k i => hq k i Ω) W (site_is_matrix S ρ b) (left_sites_commute S ρ)
    N hmono rfl hmax (by rw [hfull]; exact hinc) (by rw [hfull]; exact hcomp)
    D hD hI hJ (vonEntropy σ) hM hF
end
end Entropy
