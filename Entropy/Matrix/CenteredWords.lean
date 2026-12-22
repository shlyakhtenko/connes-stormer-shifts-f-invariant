import Entropy.Matrix.CyclicSubspaces

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H)

inductive CenteredWord : Finset G → (H →L[ℂ] H) → Prop
  | empty : CenteredWord ∅ 1
  | step {F : Finset G} {a b : H →L[ℂ] H} {x : G}
    (hx : x ∉ F) (ha : a ∈ W x) (hc : ⟪Ω,a Ω⟫_ℂ = 0)
    (h : CenteredWord F b) : CenteredWord (insert x F) (a*b)

theorem centered_inside {F : Finset G} {b : H →L[ℂ] H} (h : CenteredWord W Ω F b) :
    b ∈ sitesJoin W F := by
  induction h with
  | empty => exact (sitesJoin W _).one_mem
  | @step F a b x hx ha _ _ ih =>
    exact (sitesJoin W _).mul_mem
      ((sitesJoin_le W).mp le_rfl x (Finset.mem_insert_self _ _) ha)
      (sitesJoin_mono W (show (↑F : Set G) ⊆ ↑(insert x F : Finset G) from
        fun _ h => Finset.mem_insert_of_mem h) ih)

theorem centered_extract (hc : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    {F : Finset G} {b : H →L[ℂ] H} (h : CenteredWord W Ω F b) (x : G) (hx : x ∈ F) :
    ∃ a ∈ W x, ⟪Ω,a Ω⟫_ℂ = 0 ∧ ∃ c, CenteredWord W Ω (F.erase x) c ∧ b = a*c := by
  induction h with
  | empty => simp at hx
  | @step F a b y hy ha he hb ih =>
    by_cases hxy : x = y
    · subst y
      rw [Finset.erase_insert hy]
      exact ⟨a,ha,he,b,hb,rfl⟩
    obtain ⟨u,hu,hz,c,hc',rfl⟩ := ih ((Finset.mem_insert.mp hx).resolve_left hxy)
    rw [Finset.erase_insert_of_ne (Ne.symm hxy)]
    refine ⟨u,hu,hz,a*c,CenteredWord.step (fun h => hy (Finset.mem_of_mem_erase h)) ha he hc',?_⟩
    rw [← mul_assoc,mem_commutant_iff.mp (hc x y hxy hu) a ha,mul_assoc]

def centeredSpan (V : Set G) (N : VonNeumannAlgebra H) :=
  Submodule.span ℂ {v : H | ∃ F : Finset G, ↑F ⊆ V ∧
    ∃ b, CenteredWord W Ω F b ∧ ∃ q ∈ N, q (b Ω) = v}

theorem centered_step {V : Set G} (N : VonNeumannAlgebra H) (hΩ : ‖Ω‖ = 1)
    {F : Finset G} {b : H →L[ℂ] H} (h : CenteredWord W Ω F b) (hf : ↑F ⊆ V)
    {x : G} (hx : x ∈ V) (hn : x ∉ F) {a : H →L[ℂ] H} (ha : a ∈ W x)
    {q : H →L[ℂ] H} (hq : q ∈ N) :
    q ((a*b) Ω) ∈ centeredSpan W Ω V N := by
  let t := ⟪Ω,a Ω⟫_ℂ
  let d := a - t • (1 : H →L[ℂ] H)
  have hd : d ∈ W x := (W x).toStarSubalgebra.sub_mem ha
    ((W x).toStarSubalgebra.smul_mem (W x).one_mem t)
  have he : ⟪Ω,d Ω⟫_ℂ = 0 := by
    simp [d,t,inner_self_eq_norm_sq_to_K,hΩ]
  have heq : q ((a*b) Ω) = q ((d*b) Ω) + t • q (b Ω) := by
    simp [d,sub_mul]
  rw [heq]
  apply Submodule.add_mem
  · apply Submodule.subset_span
    exact ⟨insert x F,by rw [Finset.coe_insert]; exact Set.insert_subset hx hf,
      d*b,CenteredWord.step hn hd he h,q,hq,rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F,hf,b,h,q,hq,rfl⟩)

end
end Entropy
