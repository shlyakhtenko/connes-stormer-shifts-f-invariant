import Entropy.Matrix.DomainMarginal
import Entropy.Matrix.Independence
namespace Entropy
open Matrix Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type} [DecidableEq ι] {M : AlgebraData} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : VectorPairing M H)
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

def domainExhausts {L : D → Type} [∀ A, Fintype (L A)] [∀ A, DecidableEq (L A)]
    [∀ A, Nonempty (L A)] (x : ∀ A, Channel (fullMatrix (L A)) M) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (a : Channel (fullMatrix I) M),
    Tendsto (fun A => vonEntropy (jointDensity p a (x A)) - matrixSiteEntropy p (x A))
      atTop (𝓝 (sInf (matrixTestValues p a)))

omit [DecidableEq ι] in
theorem domain_exhausts {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (α : G →* (M ≃⋆ₐ[ℂ] M))
    {T : AlgebraData} (S : TensorSystem G T) (φ : Channel T M)
    {L : D → Type} [∀ A, Fintype (L A)] [∀ A, DecidableEq (L A)] [∀ A, Nonempty (L A)]
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (L A))
    (x : ∀ A, Channel (fullMatrix (L A)) M)
    (hp : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ y : X, ∀ b : M, p.form a b = e.symm b y)
    (hg : Generating e S α φ) (hx : ∀ A, x A = projectedRestriction S r φ A) :
    domainExhausts p x := by
  intro I fi di ni a
  exact one_sided_limit p e α S r φ hp hn hg a _ _ (fun A => by rw [hx])
    (fun A => by rw [hx])

variable {L Y Z : Finset (FreeGroup ι) → Type}
  [∀ A, Fintype (L A)] [∀ A, DecidableEq (L A)] [∀ A, Nonempty (L A)] [Subsingleton (L ∅)]
  [∀ A, Fintype (Y A)] [∀ A, DecidableEq (Y A)] [∀ A, Nonempty (Y A)] [Subsingleton (Y ∅)]
  [∀ A, Fintype (Z A)] [∀ A, DecidableEq (Z A)] [∀ A, Nonempty (Z A)] [Subsingleton (Z ∅)]
  (x : ChannelFamily M L) (u : ChannelFamily M Y) (v : ChannelFamily M Z)
  (w : ∀ A B, Channel (fullMatrix (Y A × Z B)) M)
  (hw : ∀ A B i j, w A B (single i j 1) =
    u.ch A (single i.1 j.1 1) * v.ch B (single i.2 j.2 1))

theorem domain_site_only {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype K] [DecidableEq K] [Nonempty K] [Subsingleton K]
    (a : Channel (fullMatrix I) M) (b : Channel (fullMatrix K) M) :
    vonEntropy (jointDensity p a b) = matrixSiteEntropy p a := by
  rw [entropy_trivial_right,pairing_fixed_left p a b a]
  rfl

include hw in
theorem domain_joint_rates [Fintype ι] (i : ι) (hr : 1 < Fintype.card ι)
    (α : G →* (M ≃⋆ₐ[ℂ] M))
    (hp : ∀ a b, p.form a b = p.form b a)
    (hi : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (tx : ∀ g, Translates x (Equiv.mulLeft g) (α g))
    (tu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (tv : ∀ g, Translates v (Equiv.mulLeft g) (α g))
    (hx : domainExhausts p x.ch) (hwg : domainExhausts p (fun A => w A A))
    (hz : ∀ F a b, a ≠ b → v.ch F (single a b 1) = 0)
    (he : ∀ F, sInf (matrixTestValues p (v.ch F)) = 0)
    (hy : ∀ V F, matrixSiteEntropy p (w V F) = matrixSiteEntropy p (u.ch V) + domainEntropy i F)
    (hb₀ : matrixSiteEntropy p (u.ch ∅) = 0)
    (hb : f (fun A => matrixSiteEntropy p (u.ch A)) ≠ ⊥)
    (hbot : f (fun A => sInf (matrixTestValues p (u.ch A))) = ⊥) :
    let h := fun A => matrixSiteEntropy p (x.ch A)
    let c := fun A => sInf (matrixTestValues p (x.ch A))
    f h = ⊥ ∧ f c = ⊥ ∧ channelValue h c = none := by
  intro h c
  have h₁ (U) : domainJ w p x U ∅ ∅ = h U := domain_site_only p _ _
  have h₂ (V F) : domainJ w p x ∅ V F = matrixSiteEntropy p (w V F) :=
    (joint_entropy_exchange p hp _ _).trans (domain_site_only p _ _)
  have hd (U V) : domainJ w p x U V ∅ = vonEntropy (jointDensity p (x.ch U) (u.ch V)) :=
    domain_drop_z p _ _ _ _ (hw V ∅)
  refine domain_product_rates i hr (domainJ w p x) h _ c _
    (domain_joint_ssa u v w hw p x)
    (fun g => domain_joint_invariant u v w hw p x _ _ (hi g) (tx g) (tu g) (tv g))
    h₁ (fun V F => (h₂ V F).trans (hy V F)) hb₀ ?_ ?_ ?_ ?_ hb hbot
  · intro U V F
    rw [hd]
    exact domain_classical_bound p _ _ _ _ (hw V F) (hz F)
  · intro F
    have hF := hx (v.ch F)
    rw [he] at hF
    apply hF.congr
    intro U
    rw [h₁,joint_entropy_exchange p hp,domainJ,domain_drop_y p _ _ _ _ (hw ∅ F)]
  · intro U
    apply (hwg (x.ch U)).congr
    intro W
    rw [h₂]
    rfl
  · intro V
    apply (hx (u.ch V)).congr
    intro U
    rw [h₁,hd,joint_entropy_exchange p hp]
end
end Entropy
