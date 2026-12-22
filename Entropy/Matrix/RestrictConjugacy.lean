import Entropy.Matrix.AbelianInvariant

namespace Entropy
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {M N V W : AlgebraData}

def ShiftConjugate (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (ψ : M → ℂ)
    (γ : FreeGroup ι →* (N ≃⋆ₐ[ℂ] N)) (ω : N → ℂ) : Prop :=
  ∃ θ : M ≃⋆ₐ[ℂ] N, (∀ g x, γ g (θ x) = θ (α g x)) ∧ ∀ x, ω (θ x) = ψ x

structure CentralizerAction (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (ψ : M → ℂ)
    (β : FreeGroup ι →* (V ≃⋆ₐ[ℂ] V)) (τ : V → ℂ) where
  incl : V →⋆ₐ[ℂ] M
  inj : Function.Injective incl
  range_iff : ∀ x : M, (∀ y, ψ (x*y) = ψ (y*x)) ↔ ∃ a, incl a = x
  equivariant : ∀ g a, α g (incl a) = incl (β g a)
  restrict : ∀ a, ψ (incl a) = τ a

variable {α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)} {ψ : M → ℂ}
  {γ : FreeGroup ι →* (N ≃⋆ₐ[ℂ] N)} {ω : N → ℂ}
  {β : FreeGroup ι →* (V ≃⋆ₐ[ℂ] V)} {τ : V → ℂ}
  {δ : FreeGroup ι →* (W ≃⋆ₐ[ℂ] W)} {σ : W → ℂ}

omit [DecidableEq ι] [Fintype ι] in
theorem restrict_conjugacy (c : CentralizerAction α ψ β τ) (d : CentralizerAction γ ω δ σ)
    (h : ShiftConjugate α ψ γ ω) : ShiftConjugate β τ δ σ := by
  obtain ⟨θ,he,ht⟩ := h
  have hcen (x : M) : (∀ y, ω (θ x*y) = ω (y*θ x)) ↔ ∀ y, ψ (x*y) = ψ (y*x) := by
    constructor
    · intro k y
      simpa only [← map_mul,ht] using k (θ y)
    · intro k z
      obtain ⟨y,rfl⟩ := (show Function.Surjective θ from θ.surjective) z
      rw [← map_mul,← map_mul,ht,ht,k]
  have hex (a : V) : ∃ b, d.incl b = θ (c.incl a) :=
    (d.range_iff _).mp ((hcen _).mpr ((c.range_iff _).mpr ⟨a,rfl⟩))
  choose f hf using hex
  let F : V →⋆ₐ[ℂ] W := {
    toFun := f
    map_one' := d.inj (by simp [hf])
    map_zero' := d.inj (by simp [hf])
    map_add' := fun a b => d.inj (by simp [hf])
    map_mul' := fun a b => d.inj (by simp [hf])
    commutes' := fun r => d.inj (by simp only [hf,AlgHomClass.commutes])
    map_star' := fun a => d.inj (by rw [hf,map_star,map_star,map_star,hf]) }
  have hF (a : V) : d.incl (F a) = θ (c.incl a) := hf a
  have bij : Function.Bijective F := by
    constructor
    · intro x y hxy
      apply c.inj
      apply (show Function.Injective θ from θ.injective)
      rw [← hF,← hF,hxy]
    · intro b
      obtain ⟨x,hx⟩ := (show Function.Surjective θ from θ.surjective) (d.incl b)
      obtain ⟨a,ha⟩ := (c.range_iff x).mp ((hcen x).mp
        ((d.range_iff _).mpr ⟨b,hx.symm⟩))
      exact ⟨a,d.inj (by rw [hF,ha,hx])⟩
  refine ⟨StarAlgEquiv.ofBijective F bij,?_,?_⟩
  · intro g a
    change δ g (F a) = F (β g a)
    apply d.inj
    rw [← d.equivariant,hF,he,c.equivariant,hF]
  · intro a
    change σ (F a) = τ a
    rw [← d.restrict,hF,ht,c.restrict]

theorem entropy_recovery (c : CentralizerAction α ψ β τ) (d : CentralizerAction γ ω δ σ)
    {x y : ℝ} (hx : abelianInvariant β τ = (x : EReal))
    (hy : abelianInvariant δ σ = (y : EReal))
    (h : ShiftConjugate β τ δ σ ∨ ShiftConjugate α ψ γ ω) : x = y := by
  obtain ⟨θ,he,ht⟩ := h.elim id (restrict_conjugacy c d)
  exact EReal.coe_injective (hx.symm.trans ((abelian_conjugacy β τ δ σ θ he ht).trans hy))

end
end Entropy
