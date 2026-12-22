import Entropy.Matrix.SmallerCorner

namespace Entropy
open ClosedSubmodule WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)

variable (v : H)
local notation "Ω₁" => cyclicVector (M := vnData B) ψ
local notation "Ω₂" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ
local notation "η" => tripleVector B ψ φ v


local notation "M" => finiteRows D (Fin 3)
local notation "F" => PiLp 2 (fun _ : Fin 3 => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS))
variable (N : VonNeumannAlgebra H) (σ : (vnData N).carrier →ₚ[ℂ] ℂ)

theorem smaller_graph_map (hi : N ≤ B) (hh : MatchesRestriction B N ψ φ σ v hi)
    (hsur : ∀ X ∈ D, ∃ a, X = tripleAction B ψ φ a)
    (W : StandardSubspace F) (hW : W.toClosedSubmodule = realOrbit M η) :
    ∃ R : WithLp 2 (H × σ.GNS) →L[ℂ] F,
      preservesGraph R (relativeTomitaGraph N v σ) W ∧
      R (firstColumn v) = oneSlot 2 (η 1) ∧
      ∀ x, ⟪R (firstColumn v),R (firstColumn x)⟫_ℝ = ⟪v,x⟫_ℝ := by
  obtain ⟨P,Q,hp,hq,he,ht⟩ := restricted_pair B N ψ φ σ v hi hh
  have hx := hp 1
  rw [map_one] at hx
  change P v = ψ.gnsStarAlgHom 1 Ω₁ at hx
  rw [map_one,ContinuousLinearMap.one_apply] at hx
  refine ⟨finiteCorner (1 : Fin 3) 2 ((siteIncl B ψ φ).comp P) ((jointIncl B ψ φ).comp Q),
    ?_,?_,?_⟩
  · unfold preservesGraph
    rw [hW]
    exact ⟨smaller_push B ψ φ v N σ P Q hi hp hq,smaller_pull B ψ φ v N σ P Q hsur ht⟩
  · rw [finite_corner_column,ContinuousLinearMap.comp_apply,hx]
    rfl
  intro x
  rw [inner_real_eq_re_inner,inner_real_eq_re_inner,finite_corner_column,finite_corner_column,
    finite_slot_pair_left,slot_apply,if_pos rfl,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hx,← ContinuousLinearMap.adjoint_inner_right,site_adjoint_eval]
  change (⟪Ω₁,P x⟫_ℂ).re = _
  rw [← ContinuousLinearMap.adjoint_inner_left,he]

open Matrix
theorem smaller_rate_unique [Nontrivial H] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C : VonNeumannAlgebra H} (f : Matrix ι ι ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hf : representsFactor A f) (hv : ‖v‖ = 1) (h : A ≤ C.commutant)
    (z : Matrix ι ι ℂ) (hz : ∀ i j, (star z * z) i j = siteTrace ι (single i j 1))
    (hi : A ⊔ C ≤ B)
    (hh : MatchesRestriction B (A ⊔ C) ψ φ (productPositive f v _ z) v hi)
    (hsur : ∀ X ∈ D, ∃ a, X = tripleAction B ψ φ a)
    (d : ℝ) (hd : HasTripleRate B ψ φ v d) : d = siteDivergence f v (A ⊔ C) := by
  obtain ⟨W,hW,hr⟩ := hd
  obtain ⟨R,hp,he,ht⟩ := smaller_graph_map B ψ φ v _ _ hi hh hsur W hW
  have hm := trace_rate_transfer v W f hf hv h z hz R hp ht
  rw [he] at hm
  exact phase_rate_unique hr hm
end
end Entropy
