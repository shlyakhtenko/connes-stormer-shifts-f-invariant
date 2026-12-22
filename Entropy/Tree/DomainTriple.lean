import Entropy.Tree.DomainExchange
namespace Entropy
open Finset Filter Topology
noncomputable section
variable {ι : Type} [DecidableEq ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)
local notation "P" => Finset (FreeGroup ι ⊕ FreeGroup ι)

def tripleSSA (J : D → D → D → ℝ) : Prop :=
  ∀ A B C U V F, J (A ∪ U) (B ∪ V) (C ∪ F) + J (A ∩ U) (B ∩ V) (C ∩ F) ≤
    J A B C + J U V F

theorem domain_label_gap {J : D → D → D → ℝ} (hs : tripleSSA J)
    (hz : ∀ U V F, J U V ∅ ≤ J U V F)
    (U V F : D) :
    let gap := (J U V ∅ - J U ∅ ∅) - (J U V F - J U ∅ F)
    0 ≤ gap ∧ gap ≤ J U ∅ F - J U ∅ ∅ := by
  have h := hs U V ∅ U ∅ F
  simp at h
  dsimp
  constructor <;> linarith [hz U V F]

theorem domain_fixed_label_limit {J : D → D → D → ℝ} (hs : tripleSSA J)
    (hz : ∀ U V F, J U V ∅ ≤ J U V F)
    (he : ∀ F, Tendsto (fun U => J U ∅ F - J U ∅ ∅) atTop (𝓝 0))
    {d : D → ℝ} (hd : ∀ V, Tendsto (fun U => J U V ∅ - J U ∅ ∅) atTop (𝓝 (d V)))
    (V F : D) :
    Tendsto (fun U => J U V F - J U ∅ F) atTop (𝓝 (d V)) := by
  have ht := (hd V).sub (he F)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht (hd V) ?_ ?_
  · intro U
    exact sub_le_comm.mp (domain_label_gap hs hz U V F).2
  · intro U
    exact sub_nonneg.mp (domain_label_gap hs hz U V F).1

theorem domain_label_bound {J : D → D → D → ℝ} (hs : tripleSSA J)
    (hz : ∀ U V F, J U V ∅ ≤ J U V F)
    (he : ∀ F, Tendsto (fun U => J U ∅ F - J U ∅ ∅) atTop (𝓝 0))
    {d : D → ℝ} (hd : ∀ V, Tendsto (fun U => J U V ∅ - J U ∅ ∅) atTop (𝓝 (d V)))
    (U V F : D) :
    d V ≤ J U V F - J U ∅ F ∧ J U V F - J U ∅ F ≤ J U V ∅ - J U ∅ ∅ := by
  constructor
  · apply le_of_tendsto (domain_fixed_label_limit hs hz he hd V F)
    filter_upwards [eventually_ge_atTop U] with W hW
    have h := hs U V F W ∅ F
    simp only [union_eq_right.mpr hW,inter_eq_left.mpr hW,union_empty,inter_empty,
      union_idempotent,inter_self] at h
    linarith
  · exact sub_nonneg.mp (domain_label_gap hs hz U V F).1

theorem domain_diagonal_bound {J : D → D → D → ℝ} (hs : tripleSSA J)
    {c : D → ℝ} (hc : ∀ U, Tendsto (fun W => J U W W - J ∅ W W) atTop (𝓝 (c U)))
    (U V F : D) : c U ≤ J U V F - J ∅ V F := by
  apply le_of_tendsto (hc U)
  filter_upwards [eventually_ge_atTop V,eventually_ge_atTop F] with W hv hf
  have h := hs U V F ∅ W W
  simp only [union_empty,inter_empty,union_eq_right.mpr hv,union_eq_right.mpr hf,
    inter_eq_left.mpr hv,inter_eq_left.mpr hf] at h
  linarith

def domainPair (K : D → D → ℝ) (S : P) := K S.toLeft S.toRight

omit [DecidableEq ι] in
theorem domain_pair_eval (K : D → D → ℝ) (U V : D) :
    pairEval (domainPair K) U V = K U V := by simp [pairEval,domainPair]

theorem domain_pair_sub {K : D → D → ℝ}
    (hs : ∀ A B U V, K (A ∪ U) (B ∪ V) + K (A ∩ U) (B ∩ V) ≤ K A B + K U V) :
    Submodular (domainPair K) := by
  intro A B
  simpa [domainPair,toLeft_union,toRight_union,toLeft_inter,toRight_inter] using hs A.toLeft A.toRight B.toLeft B.toRight

omit [DecidableEq ι] in
theorem domain_pair_inv (K L : D → D → ℝ) (g : G)
    (hi : ∀ U V, K (leftSet g U) (leftSet g V) = L U V) (S : P) :
    domainPair K (S.map (simultaneous g).toEmbedding) = domainPair L S := by
  rw [← S.toLeft_disjSum_toRight]
  have h (U V : D) : (U.disjSum V).map (simultaneous g).toEmbedding =
      (leftSet g U).disjSum (leftSet g V) := by
    ext x
    cases x <;> simp [leftSet,simultaneous,mem_map_equiv]
  rw [h]
  simpa [domainPair] using hi S.toLeft S.toRight

set_option maxHeartbeats 1000000 in
theorem domain_product_rates [Fintype ι] (i : ι) (hr : 1 < Fintype.card ι)
    (J : D → D → D → ℝ) (h b c d : D → ℝ)
    (hs : tripleSSA J)
    (hi : ∀ g U V F, J (leftSet g U) (leftSet g V) (leftSet g F) = J U V F)
    (hx : ∀ U, J U ∅ ∅ = h U)
    (hy : ∀ V F, J ∅ V F = b V + domainEntropy i F) (hb₀ : b ∅ = 0)
    (hz : ∀ U V F, J U V ∅ ≤ J U V F)
    (he : ∀ F, Tendsto (fun U => J U ∅ F - J U ∅ ∅) atTop (𝓝 0))
    (hc : ∀ U, Tendsto (fun W => J U W W - J ∅ W W) atTop (𝓝 (c U)))
    (hd : ∀ V, Tendsto (fun U => J U V ∅ - J U ∅ ∅) atTop (𝓝 (d V)))
    (hb : f b ≠ ⊥) (hbot : f d = ⊥) :
    f h = ⊥ ∧ f c = ⊥ ∧ channelValue h c = none := by
  let K := fun F => domainPair (fun U V => J U V F - domainEntropy i F)
  let Z := domainPair (fun U F => J U ∅ F)
  have k (F U V) : pairEval (K F) U V = J U V F - domainEntropy i F :=
    domain_pair_eval _ _ _
  have z (U F) : pairEval Z U F = J U ∅ F := domain_pair_eval _ _ _
  have ha (F) : J ∅ ∅ F = domainEntropy i F := by rw [hy,hb₀,zero_add]
  have km (S : P) : Antitone (fun F => K F S) := by
    intro F E hFE
    have a := hs S.toLeft S.toRight F ∅ ∅ E
    simp only [union_empty,inter_empty,union_eq_right.mpr hFE,inter_eq_left.mpr hFE,ha] at a
    unfold K domainPair
    linarith
  have kb (S : P) : BddBelow (Set.range (fun F => K F S)) := by
    refine ⟨c S.toLeft + b S.toRight,?_⟩
    rintro _ ⟨F,rfl⟩
    have a := domain_diagonal_bound hs hc S.toLeft S.toRight F
    rw [hy] at a
    unfold K domainPair
    linarith
  have ks (F) : Submodular (K F) := by
    apply domain_pair_sub
    intro A B U V
    have a := hs A B F U V F
    simp only [union_idempotent,inter_self] at a
    linarith
  have ki (g F S) : K (leftSet g F) (S.map (simultaneous g).toEmbedding) = K F S := by
    apply domain_pair_inv
    intro U V
    have a := hi g ∅ ∅ F
    have e : leftSet g ∅ = ∅ := by simp [leftSet]
    rw [e,ha,ha] at a
    rw [hi,a]
  let L := fun S => ⨅ F, K F S
  obtain ⟨ls,li,lt⟩ := domain_conditioning K ks ki km kb
  have ky (F V) : pairEval (K F) ∅ V = b V := by rw [k,hy,add_sub_cancel_right]
  obtain ⟨lc,ld,lb⟩ := domain_squeeze (L := L) (c := c) (d := d) lt km ky
    (by
      intro U V F
      have a := domain_diagonal_bound hs hc U V F
      rw [hy] at a
      rw [k]
      linarith)
    (by
      intro U V F
      rw [k,k,sub_sub_sub_cancel_right]
      exact (domain_label_bound hs hz he hd U V F).1)
    (by
      intro U
      apply (hc U).congr
      intro V
      rw [k,hy,add_comm,← sub_sub])
    (by
      intro U V F
      simp only [k,sub_sub_sub_cancel_right]
      exact (domain_label_bound hs hz he hd U V F).2)
    (by
      intro V
      simp only [k,sub_sub_sub_cancel_right]
      exact hd V)
  refine domain_two_exchanges i hr (Z := Z) (L := L) (h₀ := fun U => pairEval L U ∅)
    ?_ ?_ (funext fun U => (z U ∅).trans (hx U)) (funext fun F => (z ∅ F).trans (ha F))
    ?_ ?_ ls li rfl lb lc ld hb hbot
  · apply domain_pair_sub
    intro A B U V
    simpa using hs A ∅ B U ∅ V
  · intro g S
    apply domain_pair_inv
    intro U F
    simpa [leftSet] using hi g U ∅ F
  · intro U
    apply (lt (U.disjSum ∅)).congr
    intro F
    simp only [z,ha]
    exact k F U ∅
  · intro F
    simp only [z]
    exact he F
end
end Entropy
