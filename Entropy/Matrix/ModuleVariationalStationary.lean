import Entropy.Matrix.ModuleVariationalJoint
import Entropy.Matrix.ModuleVariationalDensity
namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000
variable {G : Type} [DecidableEq G] {M N : AlgebraData}
  {D E : Finset G → Type} [∀ U, Fintype (D U)] [∀ U, DecidableEq (D U)]
  [∀ U, Fintype (E U)] [∀ U, DecidableEq (E U)]
  (f : M →ₗ[ℂ] N →ₗ[ℂ] ℂ) (u : ChannelFamily M D) (v : ChannelFamily N E)

theorem module_joint_invariant (ρ : ∀ A B, Density (D A × E B))
    (he : ∀ A B i j, (ρ A B).matrix i j =
      f (u.ch A (single j.1 i.1 1)) (v.ch B (single i.2 j.2 1)))
    (g : G ≃ G) (θ : M ≃⋆ₐ[ℂ] M) (σ : N ≃⋆ₐ[ℂ] N)
    (hp : ∀ a b, f (θ a) (σ b) = f a b)
    (hu : Translates u g θ) (hv : Translates v g σ) (C : Finset (G ⊕ G)) :
    let L := fun S : Finset (G ⊕ G) => vonEntropy (ρ S.toLeft S.toRight)
    L (C.map (Equiv.sumCongr g g).toEmbedding) = L C := by
  intro L
  suffices h : ∀ A B : Finset G, L
      ((A.disjSum B).map (Equiv.sumCongr g g).toEmbedding) = L (A.disjSum B) by
    simpa only [toLeft_disjSum_toRight] using h C.toLeft C.toRight
  intro A B
  have hm : (A.disjSum B).map (Equiv.sumCongr g g).toEmbedding =
      (A.map g.toEmbedding).disjSum (B.map g.toEmbedding) := by
    ext x
    cases x <;> simp [mem_map_equiv]
  have ev (A B : Finset G) : L (A.disjSum B) = vonEntropy (ρ A B) :=
    congrArg₂ (fun U V => vonEntropy (ρ U V)) toLeft_disjSum toRight_disjSum
  rw [hm,ev,ev]
  obtain ⟨a,ha⟩ := hu A
  obtain ⟨b,hb⟩ := hv B
  rw [← relabel_entropy (Equiv.prodCongr a b)]
  apply congrArg vonEntropy
  apply density_ext
  ext i j
  simp only [relabel,Matrix.submatrix_apply,he,Equiv.prodCongr_apply,Prod.map,ha,hb,hp]

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [DecidableEq ι]
local notation "Γ" => FreeGroup ι

theorem module_joint_entropy
    {I K : Finset Γ → Type} [∀ U, Fintype (I U)] [∀ U, DecidableEq (I U)]
    [∀ U, Nonempty (I U)] [∀ U, Fintype (K U)] [∀ U, DecidableEq (K U)]
    [Subsingleton (K ∅)]
    (l : ChannelFamily M I) (r : ChannelFamily N K)
    (α : Γ →* (M ≃⋆ₐ[ℂ] M)) (β : Γ →* (N ≃⋆ₐ[ℂ] N))
    (hs : ∀ g a b, f (α g a) (β g b) = f a b)
    (hl : ∀ g, Translates l (Equiv.mulLeft g) (α g))
    (hr : ∀ g, Translates r (Equiv.mulLeft g) (β g))
    (W : Γ → VonNeumannAlgebra H) (z : H) (hz : ‖z‖ = 1)
    (Q : ∀ B, LabelPartition (K B) (operatorData H))
    (g : ∀ A, Matrix (I A) (I A) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hg : ∀ A : Finset Γ, representsFactor (sitesJoin W A) (g A))
    (hc : ∀ A B : Finset Γ, sitesJoin W A ≤ (partitionAlgebra (Q B)).commutant)
    (he : ∀ A B i j a b, f (l.ch A (single j i 1)) (r.ch B (single a b 1)) =
      if a = b then vecForm z (siteUnit (g A) j i * projectionAtom (Q B) a) else 0) :
    ∃ L : Finset (Γ ⊕ Γ) → ℝ, Submodular L ∧
      (∀ t S, L (S.map (simultaneous t).toEmbedding) = L S) ∧
      (∀ A B, pairEval L A B = partitionJoint (Q B) z W A) ∧
      ∀ A, pairEval L A ∅ = siteConditional z W A ⊥ := by
  choose ρ hρ using fun A B => module_partition_state (Q B) z hz (g A) (hg A) (hc A B)
  have hd (A B) (i j : I A × K B) : (ρ A B).matrix i j =
      f (l.ch A (single j.1 i.1 1)) (r.ch B (single i.2 j.2 1)) :=
    (hρ A B _ _ _ _).trans (he A B _ _ _ _).symm
  let L := fun S : Finset (Γ ⊕ Γ) => vonEntropy (ρ S.toLeft S.toRight)
  have ht (A B) : pairEval L A B = partitionJoint (Q B) z W A := by
    have ev : pairEval L A B = vonEntropy (ρ A B) :=
      congrArg₂ (fun U V => vonEntropy (ρ U V)) toLeft_disjSum toRight_disjSum
    rw [ev]
    exact partition_density (Q B) z hz (g A) (hg A) (hc A B) (ρ A B) (hρ A B)
  refine ⟨L,module_joint_law f l r ρ hd,
    fun t => module_joint_invariant f l r ρ hd _ _ _ (hs t) (hl t) (hr t),ht,?_⟩
  have h1 (i : K ∅) : projectionAtom (Q ∅) i = 1 := by
    letI : Unique (K ∅) := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
    have h := projection_total (Q ∅)
    rw [Fintype.sum_unique] at h
    exact h
  have h0 : partitionAlgebra (Q ∅) = ⊥ := by
    apply eq_bot_iff.mpr
    apply partition_le
    intro i
    rw [h1]
    exact (⊥ : VonNeumannAlgebra H).one_mem
  intro A
  rw [ht,partitionJoint,h0]
  simp [spectralSum,branchMass,h1,hz]
end
end Entropy
