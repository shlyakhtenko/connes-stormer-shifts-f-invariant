import Entropy.Matrix.DomainTransfer
import Entropy.Matrix.GeneratorChart
namespace Entropy
open Finset Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [DecidableEq ι] [Fintype ι] {M : AlgebraData} {H : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : VectorPairing M H)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))

def domainFailure : Prop :=
  actionValue p e α = none ∧
  ∀ (T : AlgebraData) (S : TensorSystem (FreeGroup ι) T) (φ : Channel T M),
    Generating e S α φ → Nonempty (GeneratorChart S φ α) ∧
    ∀ x : GeneratorChart S φ α,
      let h := fun A => matrixSiteEntropy p (x.family.ch A)
      let c := fun A => sInf (matrixTestValues p (x.family.ch A))
      f h = ⊥ ∧ f c = ⊥ ∧ channelValue h c = none

theorem domain_every_generator [Nontrivial M] (i : ι) (hr : 1 < Fintype.card ι)
    (hp : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ y : X, ∀ b : M, p.form a b = e.symm b y)
    (hi : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    {Y Z : Finset (FreeGroup ι) → Type}
    [∀ A, Fintype (Y A)] [∀ A, DecidableEq (Y A)] [∀ A, Nonempty (Y A)] [Subsingleton (Y ∅)]
    [∀ A, Fintype (Z A)] [∀ A, DecidableEq (Z A)] [∀ A, Nonempty (Z A)] [Subsingleton (Z ∅)]
    (u : ChannelFamily M Y) (v : ChannelFamily M Z)
    (w : ∀ A B, Channel (fullMatrix (Y A × Z B)) M)
    (hw : ∀ A B i j, w A B (single i j 1) =
      u.ch A (single i.1 j.1 1) * v.ch B (single i.2 j.2 1))
    (tu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (tv : ∀ g, Translates v (Equiv.mulLeft g) (α g))
    (hwg : domainExhausts p (fun A => w A A))
    (hz : ∀ F a b, a ≠ b → v.ch F (single a b 1) = 0)
    (he : ∀ F, sInf (matrixTestValues p (v.ch F)) = 0)
    (hy : ∀ V F, matrixSiteEntropy p (w V F) = matrixSiteEntropy p (u.ch V) + domainEntropy i F)
    (hb₀ : matrixSiteEntropy p (u.ch ∅) = 0)
    (hb : f (fun A => matrixSiteEntropy p (u.ch A)) ≠ ⊥)
    (hbot : f (fun A => sInf (matrixTestValues p (u.ch A))) = ⊥) :
    domainFailure p e α := by
  have hall (T : AlgebraData) (S : TensorSystem (FreeGroup ι) T) (φ : Channel T M)
      (hg : Generating e S α φ) (x : GeneratorChart S φ α) :=
    domain_joint_rates p x.family u v w hw i hr α hp hi x.translate tu tv
      (domain_exhausts p e α S φ x.retract x.family.ch hp hn hg x.restrict)
      hwg hz he hy hb₀ hb hbot
  refine ⟨(actionValue_none p e α).mpr ?_,fun T S φ hg => ⟨generator_chart_exists hg,hall T S φ hg⟩⟩
  rintro ⟨a,T,S,φ,D,fd,dd,nd,sd,r,x,hg,hx,tx,ha⟩
  have h := (hall T S φ hg ⟨D,r,x,hx,tx⟩).2.2
  cases ha.symm.trans h
end
end Entropy
