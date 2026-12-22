import Entropy.Matrix.TensorShift
import Entropy.Matrix.GramChannel

namespace Entropy
open Finset Matrix
noncomputable section
variable {G F : Type} [DecidableEq G] {T : AlgebraData} (s : SiteUnits G F T)

def insertConfig {A : Finset G} {g : G} (hg : g ∉ A) :
    F × Config A F ≃ Config (insert g A) F :=
  (Equiv.prodCongr
    (show F ≃ Config {g} F from
      { toFun := fun a _ => a
        invFun := fun x => x ⟨g,by simp⟩
        left_inv := fun _ => rfl
        right_inv := by
          intro x
          funext i
          exact congrArg x (Subtype.ext (mem_singleton.mp i.property).symm) })
    (Equiv.refl _)).trans (mergeConfig (Finset.disjoint_singleton_left.mpr hg) (singleton_union _ _))

theorem word_insert {A : Finset G} {g : G} (hg : g ∉ A)
    (x y : F × Config A F) :
    tensorWord s (insertConfig hg x) (insertConfig hg y) =
      s.unit g x.1 y.1 * tensorWord s x.2 y.2 := by
  have he := word_split s (Finset.disjoint_singleton_left.mpr hg) (singleton_union g A)
    (fun _ => x.1) (fun _ => y.1) x.2 y.2
  have h : tensorWord s (A := {g}) (fun _ => x.1) (fun _ => y.1) = s.unit g x.1 y.1 := by
    simp [tensorWord,wordEntry]
  rw [h] at he
  exact he

variable [Fintype F]

theorem word_normalized (hu : ∀ g, ∑ i, s.unit g i i = 1) (A : Finset G) :
    ∑ i : Config A F, tensorWord s i i = 1 := by
  induction A using Finset.induction_on with
  | empty =>
    letI : Unique (Config (∅ : Finset G) F) :=
      { default := fun i => False.elim (notMem_empty _ i.property)
        uniq := fun x => funext fun i => False.elim (notMem_empty _ i.property) }
    rw [Fintype.sum_unique]
    simp [tensorWord]
  | @insert g A hg ih =>
    rw [← (insertConfig (F := F) hg).sum_comp (fun x => tensorWord s x x),Fintype.sum_prod_type]
    simp_rw [word_insert,← Finset.mul_sum,ih,mul_one]
    exact hu g

variable {τ : Type} [Fintype τ]
omit [Fintype F] in
theorem word_gram (b : G → τ → F → T)
    (hb : ∀ g i j, s.unit g i j = ∑ t, star (b g t i) * b g t j)
    (hc : ∀ g h, g ≠ h → ∀ t i j k, Commute (b g t i) (s.unit h j k))
    (A : Finset G) :
    ∃ (L : Type) (_ : Fintype L) (a : L → Config A F → T),
      ∀ x y, tensorWord s x y = ∑ l, star (a l x) * a l y := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ _ => 1,?_⟩
    intros
    simp [tensorWord]
  | @insert g A hg ih =>
    obtain ⟨L,fl,a,ha⟩ := ih
    let e := insertConfig (F := F) hg
    refine ⟨τ × L,inferInstance,fun t x => a t.2 (e.symm x).2 * b g t.1 (e.symm x).1,?_⟩
    intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
    rw [show e = insertConfig hg from rfl,word_insert,hb,Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    have he : Commute (b g t y.1) (tensorWord s x.2 y.2) := by
      apply noncommProd_commute
      intro k hk
      rw [wordEntry,dif_pos hk]
      exact hc g k (fun h => hg (h.symm ▸ hk)) _ _ _ _
    rw [mul_assoc,he.eq,ha,Finset.sum_mul,Finset.mul_sum]
    simp only [star_mul,mul_assoc]

variable [DecidableEq F] [Nonempty F] {B : AlgebraData}

def localUnits (site : G → (B →⋆ₐ[ℂ] T))
    (hc : ∀ g h, g ≠ h → ∀ x y, Commute (site g x) (site h y))
    (u : Channel (fullMatrix F) B) : SiteUnits G F T where
  unit g i j := site g (u (single i j 1))
  comm g h hne _ _ _ _ := hc g h hne _ _

theorem tensor_channel_exists (site : G → (B →⋆ₐ[ℂ] T))
    (hc : ∀ g h, g ≠ h → ∀ x y, Commute (site g x) (site h y))
    (u : Channel (fullMatrix F) B) (A : Finset G) :
    ∃ w : Channel (fullMatrix (Config A F)) T, ∀ i j,
      w (single i j 1) = tensorWord (localUnits site hc u) i j := by
  let m := localUnits site hc u
  obtain ⟨b,hb⟩ := unit_gram u
  have he (g : G) (i j : F) : m.unit g i j =
      ∑ t, star (site g (b t i)) * site g (b t j) := by
    change site g (u (single i j 1)) = _
    rw [hb,map_sum]
    simp only [map_mul,map_star]
  have hu (g : G) : ∑ i, m.unit g i i = 1 := by
    change ∑ i, site g (u (single i i 1)) = 1
    rw [← map_sum,← map_sum,Matrix.sum_single_one,u.unital,map_one]
  obtain ⟨L,fl,a,ha⟩ := word_gram m (fun g t i => site g (b t i)) he
    (fun g h hne _ _ _ _ => hc g h hne _ _) A
  exact ⟨gramChannel (fun i j => tensorWord m i j) a ha (word_normalized m hu A),
    fromUnits_single _⟩

theorem covariant_tensor_family {M : AlgebraData}
    (site : G → (B →⋆ₐ[ℂ] T))
    (hc : ∀ g h, g ≠ h → ∀ x y, Commute (site g x) (site h y))
    (u : Channel (fullMatrix F) B) (φ : Channel T M) :
    ∃ w : ChannelFamily M (fun A : Finset G => Config A F),
      (∀ A i j, w.ch A (single i j 1) = φ (tensorWord (localUnits site hc u) i j)) ∧
      ∀ (g : G ≃ G) (θ : T ≃⋆ₐ[ℂ] T) (σ : M ≃⋆ₐ[ℂ] M),
        (∀ a x, site (g a) x = θ (site a x)) → (∀ x, φ (θ x) = σ (φ x)) →
        ∀ A i j, w.ch (A.map g.toEmbedding)
          (single (mapConfig g A i) (mapConfig g A j) 1) = σ (w.ch A (single i j 1)) := by
  choose inc hw using tensor_channel_exists site hc u
  refine ⟨tensorFamily (localUnits site hc u) inc hw φ,?_,?_⟩
  · intro A i j
    exact congrArg φ.cp (hw A i j)
  intro g θ σ hs he
  exact tensorFamily_shift _ g θ (fun a _ _ => hs a _) inc hw φ σ he

end
end Entropy
