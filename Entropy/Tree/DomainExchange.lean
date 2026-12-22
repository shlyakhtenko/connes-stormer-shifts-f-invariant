import Entropy.Tree.DomainQuotient
import Entropy.Tree.ConditionalLimit
import Entropy.Channel.Normalization
namespace Entropy
open Finset Filter Topology
noncomputable section
variable {ι : Type} [DecidableEq ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset G
local notation "P" => Finset (G ⊕ G)

/-- For each fixed label block F, K F is the joint entropy conditional on that block. -/
theorem domain_conditioning (K : D → P → ℝ)
    (hs : ∀ F, Submodular (K F))
    (hi : ∀ g F U, K (leftSet g F) (U.map (simultaneous g).toEmbedding) = K F U)
    (hm : ∀ U, Antitone (fun F => K F U))
    (hb : ∀ U, BddBelow (Set.range (fun F => K F U))) :
    let L := fun U => ⨅ F, K F U
    Submodular L ∧ (∀ g U, L (U.map (simultaneous g).toEmbedding) = L U) ∧
    (∀ U, Tendsto (fun F => K F U) atTop (𝓝 (L U))) := by
  intro L
  have ht (U) : Tendsto (fun F => K F U) atTop (𝓝 (L U)) :=
    tendsto_atTop_ciInf (hm U) (hb U)
  refine ⟨?_,?_,ht⟩
  · intro A B
    exact le_of_tendsto_of_tendsto ((ht _).add (ht _)) ((ht A).add (ht B))
      (Eventually.of_forall fun F => hs F A B)
  intro g U
  exact tendsto_nhds_unique ((ht _).comp (leftSet_top g))
    ((ht U).congr (fun F => (hi g F U).symm))

omit [DecidableEq ι] in
theorem domain_squeeze {K : D → P → ℝ} {L : P → ℝ} {c d b : D → ℝ}
    (ht : ∀ U, Tendsto (fun F => K F U) atTop (𝓝 (L U)))
    (hm : ∀ U, Antitone (fun F => K F U))
    (hy : ∀ F V, pairEval (K F) ∅ V = b V)
    (hx : ∀ U V F, c U ≤ pairEval (K F) U V - b V)
    (hd : ∀ U V F, d V ≤ pairEval (K F) U V - pairEval (K F) U ∅)
    (hc : ∀ U, Tendsto (fun V => pairEval (K V) U V - b V) atTop (𝓝 (c U)))
    (hyz : ∀ U V F, pairEval (K F) U V - pairEval (K F) U ∅ ≤
      pairEval (K ∅) U V - pairEval (K ∅) U ∅)
    (he : Conditional (pairEval (K ∅)) d) :
    Conditional (fun V U => pairEval L U V) c ∧ Conditional (pairEval L) d ∧
    (fun V => pairEval L ∅ V) = b := by
  have hle (F U V) : pairEval L U V ≤ pairEval (K F) U V :=
    le_of_tendsto (ht _) (by
      filter_upwards [eventually_ge_atTop F] with E hE
      exact hm _ hE)
  have hby (V) : pairEval L ∅ V = b V :=
    tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr (fun F => (hy F V).symm))
  refine ⟨?_,?_,funext hby⟩
  · intro U
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc U)
    · intro V
      simp only [hby]
      exact ge_of_tendsto ((ht _).sub_const _) (Eventually.of_forall (hx U V))
    intro V
    simp only [hby]
    exact sub_le_sub (hle V U V) le_rfl
  intro V
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (he V)
  · intro U
    exact ge_of_tendsto ((ht _).sub (ht _)) (Eventually.of_forall (hd U V))
  intro U
  exact le_of_tendsto ((ht _).sub (ht _)) (Eventually.of_forall (hyz U V))

variable [Fintype ι]

theorem domain_two_exchanges (i : ι) (hr : 1 < Fintype.card ι)
    {Z L : P → ℝ} {h h₀ b c d : D → ℝ}
    (zs : Submodular Z) (zi : ∀ g U, Z (U.map (simultaneous g).toEmbedding) = Z U)
    (zh : (fun U => pairEval Z U ∅) = h)
    (za : (fun V => pairEval Z ∅ V) = domainEntropy i)
    (zx : Conditional (fun V U => pairEval Z U V) h₀)
    (zz : Conditional (pairEval Z) (fun _ => 0))
    (ls : Submodular L) (li : ∀ g U, L (U.map (simultaneous g).toEmbedding) = L U)
    (lh : (fun U => pairEval L U ∅) = h₀)
    (lb : (fun V => pairEval L ∅ V) = b)
    (lc : Conditional (fun V U => pairEval L U V) c) (ld : Conditional (pairEval L) d)
    (hb : f b ≠ ⊥) (hd : f d = ⊥) :
    f h = ⊥ ∧ f c = ⊥ ∧ channelValue h c = none := by
  obtain ⟨_,_,_,_,z₁,z₂⟩ := exchange_exhaustions zs zi zx zz
  obtain ⟨_,_,_,_,l₁,l₂⟩ := exchange_exhaustions ls li lc ld
  have e := z₁.symm.trans z₂
  have e' := l₂.symm.trans l₁
  have hz : f (ι := ι) (fun _ => 0) = 0 := by
    letI : Nonempty {A : D // Rooted A} := ⟨⟨_,ball_rooted 0⟩⟩
    simp [f,F]
  rw [zh,za,hz,add_zero,domain_entropy_bot i hr,EReal.bot_add] at e
  rw [lb,lh,hd,EReal.add_bot] at e'
  have ec := (EReal.add_eq_bot_iff.mp e').resolve_left hb
  exact ⟨e,ec,(channel_undefined h c).mpr ⟨e,ec⟩⟩
end
end Entropy
