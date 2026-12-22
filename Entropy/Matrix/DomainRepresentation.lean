import Entropy.Matrix.DomainGeneration
import Entropy.Matrix.DomainExtension
namespace Entropy
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
attribute [local instance] vpGroup vpSpace
variable {G : Type} [Group G] [DecidableEq G] {T : AlgebraData} (ω : T →ₚ[ℂ] ℂ)
  (γ : G →* (T ≃⋆ₐ[ℂ] T)) (hi : ∀ g a, ω (γ g a) = ω a)
  {D : Finset G → Type} [∀ A, Fintype (D A)] [∀ A, DecidableEq (D A)]
  (u : ChannelFamily T D)

theorem domain_rep_stable (ht : ∀ g, Translates u (Equiv.mulLeft g) (γ g))
    (g : G) (a : ω.GNS →L[ℂ] ω.GNS) :
    let N := generatedVN (domainLocals u ω.gnsStarAlgHom)
    a ∈ N ↔ (cyclicShift ω γ hi g).conjStarAlgEquiv a ∈ N := by
  intro N
  have h (k : G) (b) (hb : b ∈ N) : (cyclicShift ω γ hi k).conjStarAlgEquiv b ∈ N := by
    refine domain_generated_stable _ _ ?_ b hb
    rintro _ ⟨A,X,rfl⟩
    rw [cyclicShift_covariant]
    let B := A.map (Equiv.mulLeft k).toEmbedding
    let V := domainRange (u.ch B)
    obtain ⟨e,he⟩ := ht k A
    have hm : γ k (u.ch A X) ∈ V := by
      refine domain_unit_induction (u.ch A) (fun x => γ k x ∈ V) ?_ ?_ ?_ ?_ X
      · dsimp only; rw [map_zero]; exact V.zero_mem
      · intro x y hx hy
        rw [map_add]; exact V.add_mem hx hy
      · intro c x hx
        rw [map_smul]; exact V.smul_mem c hx
      intro i j
      exact ⟨_,he i j⟩
    obtain ⟨Y,hY⟩ := hm
    exact ⟨B,Y,congrArg ω.gnsStarAlgHom hY⟩
  refine ⟨h g a,fun ha => ?_⟩
  have he := h g⁻¹ _ ha
  rw [map_inv] at he
  change (cyclicShift ω γ hi g).conjStarAlgEquiv.symm
    ((cyclicShift ω γ hi g).conjStarAlgEquiv a) ∈ N at he
  rwa [StarAlgEquiv.symm_apply_apply] at he

theorem domain_rep_trace (ht : ∀ a b, ω (a*b) = ω (b*a)) (h₁ : ω 1 = 1) :
    let N := generatedVN (domainLocals u ω.gnsStarAlgHom)
    let ξ := cyclicVector ω
    N ≤ normalClosure ω.gnsStarAlgHom ∧ ⟪ξ,ξ⟫_ℂ = 1 ∧ (∀ a ∈ N, a ξ = 0 → a = 0) ∧
    ∀ a ∈ N, ∀ b ∈ N, ⟪ξ,a (b ξ)⟫_ℂ = ⟪ξ,b (a ξ)⟫_ℂ := by
  intro N ξ
  have hn : N ≤ normalClosure ω.gnsStarAlgHom := by
    apply generatedVN_le
    rintro _ ⟨A,X,rfl⟩
    exact normalClosure_contains _ _
  obtain ⟨tr,sep⟩ := domain_gns_trace ω ht
  refine ⟨hn,?_,fun a ha => sep a (hn ha),fun a ha b hb => tr a (hn ha) b (hn hb)⟩
  simpa only [map_one,ContinuousLinearMap.one_apply,star_one,one_mul,h₁] using cyclic_pair ω 1 1

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : VonNeumannAlgebra H) (ξ : H)
  (U : G →* (H ≃ₗᵢ[ℂ] H)) (hu : ∀ g a, a ∈ N ↔ (U g).conjStarAlgEquiv a ∈ N)

theorem domain_trace_invariant (hf : ∀ g, U g ξ = ξ) (g : G) (a : N.toStarSubalgebra) :
    ⟪ξ,(vnAction N U hu g a : N.toStarSubalgebra).val ξ⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ := by
  change ⟪ξ,(U g).conjStarAlgEquiv a.val ξ⟫_ℂ = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show (U g).symm ξ = ξ from (U g).symm_apply_eq.mpr (hf g).symm,
    ← (U g).inner_map_map ξ (a.val ξ),hf]

theorem domain_rep_block {I K : Type} [DecidableEq I] [Fintype I]
    (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
    (a : Channel (fullMatrix I) T) (b : Channel (fullMatrix I) (vnData N))
    (hb : ∀ x, (b x : N.toStarSubalgebra).val = π (a x))
    (r : I → K) (h : DomainBlock (fun i j => a (single i j 1)) r) :
    DomainBlock (fun i j => b (single i j 1)) r := by
  constructor
  · intro i j
    rw [← channel_star,star_eq_conjTranspose,conjTranspose_single,star_one]
  · intro i j hij
    apply Subtype.ext
    rw [hb,h.van i j hij,map_zero]
    rfl
  intro i j k l hij hkl
  apply Subtype.ext
  change (b (single i j 1) : N.toStarSubalgebra).val * (b (single k l 1) : N.toStarSubalgebra).val = _
  rw [hb,hb,← map_mul,h.mul i j k l hij hkl]
  split
  · rw [hb]
  rw [map_zero]
  rfl
end
end Entropy
