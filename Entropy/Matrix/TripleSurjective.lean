import Entropy.Matrix.TripleAction
import Entropy.Matrix.RowCorners

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 160000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)

theorem triple_left [Fintype ι] (w : ι → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    {X : T →L[ℂ] T} (hx : X ∈ tripleAlgebra B ψ φ) :
    ∃ a : vnData B, ∀ x : T, (X x).ofLp.1 = pairAction B ψ a x.ofLp.1 := by
  exact generated_pair_action B ψ w hw (tripleAction B ψ φ) (fstL 2 ℂ E φ.GNS)
    firstColumn (fun _ => rfl) (triple_action_star B ψ φ) (fun _ _ => rfl) (by
      intro c y
      change toLp 2 (pairAction B ψ c y,φ.gnsStarAlgHom c 0) = _
      rw [map_zero]
      rfl) hx

theorem triple_drop_apply (x : T) :
    tripleDrop B ψ φ x = toLp 2 (x.ofLp.1.ofLp.1,x.ofLp.2) := rfl

theorem triple_insert_apply (x : G) :
    tripleInsert B ψ φ x = toLp 2 (toLp 2 (x.ofLp.1,0),x.ofLp.2) := rfl

theorem triple_apply (a : vnData B) (x : T) :
    tripleAction B ψ φ a x =
      toLp 2 (pairAction B ψ a x.ofLp.1,φ.gnsStarAlgHom a x.ofLp.2) := rfl

theorem pair_apply (a : vnData B) (x : E) :
    pairAction B ψ a x = toLp 2 (a.val x.ofLp.1,ψ.gnsStarAlgHom a x.ofLp.2) := rfl

theorem drop_insert (x : G) : tripleDrop B ψ φ (tripleInsert B ψ φ x) = x := by
  rw [triple_drop_apply,triple_insert_apply,ofLp_toLp,ofLp_toLp]

theorem drop_fst (x : T) :
    (tripleDrop B ψ φ x).ofLp.1 = x.ofLp.1.ofLp.1 := by rw [triple_drop_apply,ofLp_toLp]
theorem drop_snd (x : T) :
    (tripleDrop B ψ φ x).ofLp.2 = x.ofLp.2 := by rw [triple_drop_apply,ofLp_toLp]
theorem triple_fst (a : vnData B) (x : T) :
    (tripleAction B ψ φ a x).ofLp.1 = pairAction B ψ a x.ofLp.1 := by rw [triple_apply,ofLp_toLp]
theorem triple_snd (a : vnData B) (x : T) :
    (tripleAction B ψ φ a x).ofLp.2 = φ.gnsStarAlgHom a x.ofLp.2 := by rw [triple_apply,ofLp_toLp]
theorem pair_fst (a : vnData B) (x : E) :
    (pairAction B ψ a x).ofLp.1 = a.val x.ofLp.1 := by rw [pair_apply,ofLp_toLp]
theorem pair_snd (a : vnData B) (x : E) :
    (pairAction B ψ a x).ofLp.2 = ψ.gnsStarAlgHom a x.ofLp.2 := by rw [pair_apply,ofLp_toLp]
theorem insert_fst (x : G) : (tripleInsert B ψ φ x).ofLp.1 = toLp 2 (x.ofLp.1,0) := by
  rw [triple_insert_apply,ofLp_toLp]
theorem insert_snd (x : G) : (tripleInsert B ψ φ x).ofLp.2 = x.ofLp.2 := by
  rw [triple_insert_apply,ofLp_toLp]

theorem drop_intertwine (a : vnData B) (x : T) :
    tripleDrop B ψ φ (tripleAction B ψ φ a x) = pairAction B φ a (tripleDrop B ψ φ x) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rw [drop_fst,triple_fst,pair_fst,pair_fst,drop_fst]
  · rw [drop_snd,triple_snd,pair_snd,drop_snd]

theorem insert_intertwine (a : vnData B) (x : G) :
    tripleAction B ψ φ a (tripleInsert B ψ φ x) = tripleInsert B ψ φ (pairAction B φ a x) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rw [triple_fst,insert_fst,insert_fst,pair_fst,pair_apply,ofLp_toLp]
    simp
  · rw [triple_snd,insert_snd,insert_snd,pair_snd]

theorem triple_right [Fintype ι] (u : ι → H)
    (hu : ∀ a : vnData B, φ a = ∑ i, ⟪u i,a.val (u i)⟫_ℂ)
    {X : T →L[ℂ] T} (hx : X ∈ tripleAlgebra B ψ φ) :
    ∃ b : vnData B, ∀ x, tripleDrop B ψ φ (X x) = pairAction B φ b (tripleDrop B ψ φ x) := by
  exact generated_pair_action B φ u hu (tripleAction B ψ φ) (tripleDrop B ψ φ)
    (tripleInsert B ψ φ) (drop_insert B ψ φ) (triple_action_star B ψ φ)
    (drop_intertwine B ψ φ) (insert_intertwine B ψ φ) hx

theorem triple_action_surjective {κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → H) (u : κ → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    (hu : ∀ a : vnData B, φ a = ∑ i, ⟪u i,a.val (u i)⟫_ℂ)
    {X : T →L[ℂ] T} (hx : X ∈ tripleAlgebra B ψ φ) :
    ∃ a : vnData B, X = tripleAction B ψ φ a := by
  obtain ⟨a,ha⟩ := triple_left B ψ φ w hw hx
  obtain ⟨b,hb⟩ := triple_right B ψ φ u hu hx
  have he : a = b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    let y : T := firstColumn (firstColumn x)
    have h₁ := congrArg (fun z : E => z.ofLp.1) (ha y)
    have h₂ := congrArg (fun z : G => z.ofLp.1) (hb y)
    dsimp only at h₁ h₂
    rw [drop_fst,pair_fst,drop_fst] at h₂
    rw [pair_fst] at h₁
    exact h₁.symm.trans h₂
  rw [← he] at hb
  refine ⟨a,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rw [triple_fst,ha]
  have h₂ := congrArg (fun z : G => z.ofLp.2) (hb x)
  dsimp only at h₂
  rw [drop_snd,pair_snd,drop_snd] at h₂
  rw [triple_snd]
  exact h₂
end
end Entropy
