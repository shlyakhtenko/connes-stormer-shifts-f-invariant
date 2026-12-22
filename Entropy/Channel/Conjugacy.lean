import Entropy.Channel.Value

namespace Entropy
open Matrix
noncomputable section
variable {M N : AlgebraData} {ι : Type} [DecidableEq ι] [Fintype ι]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {p : VectorPairing M H} {q : VectorPairing N K}
  {e : StrongDual ℂ X ≃ₗᵢ[ℂ] M} {d : StrongDual ℂ Y ≃ₗᵢ[ℂ] N}
  {α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)} {β : FreeGroup ι →* (N ≃⋆ₐ[ℂ] N)}
  (θ : M ≃⋆ₐ[ℂ] N)

def transportFamily {δ : Finset (FreeGroup ι) → Type} [∀ A, Fintype (δ A)]
    [∀ A, DecidableEq (δ A)] (u : ChannelFamily M δ) : ChannelFamily N δ where
  ch A := transportChannel θ (u.ch A)
  split := u.split
  assoc := u.assoc
  left h e i j := by
    have he := congrArg θ (u.left h e i j)
    rw [map_sum] at he
    exact he
  right h e i j := by
    have he := congrArg θ (u.right h e i j)
    rw [map_sum] at he
    exact he

theorem transport_realization
    (he : ∀ g a, θ (α g a) = β g (θ a))
    (hn : ∀ y : Y, ∃ x : X, ∀ a : M, d.symm (θ a) y = e.symm a x)
    (hp : ∀ a b, q.form (θ a) (θ b) = p.form a b)
    {x : EReal} (h : realizesValue p e α x) : realizesValue q d β x := by
  obtain ⟨T,S,φ,δ,fd,dd,nd,sd,r,u,hφ,hu,tu,hx⟩ := h
  refine ⟨T,S,transportChannel θ φ,δ,fd,dd,nd,sd,r,transportFamily θ u,
    transport_generating θ hφ he hn,?_,?_,?_⟩
  · intro A
    change transportChannel θ (u.ch A) = _
    rw [hu]
    apply channel_ext
    intro a
    rfl
  · intro g A
    obtain ⟨k,hk⟩ := tu g A
    refine ⟨k,fun i j => ?_⟩
    exact (congrArg θ (hk i j)).trans (he g _)
  · simp only [transportFamily,matrixSiteEntropy,transport_joint θ p q hp,
      transport_tests θ p q hp]
    exact hx

theorem conjugate_action_value
    (he : ∀ g a, θ (α g a) = β g (θ a))
    (hn : ∀ y : Y, ∃ x : X, ∀ a : M, d.symm (θ a) y = e.symm a x)
    (hn' : ∀ x : X, ∃ y : Y, ∀ b : N, e.symm (θ.symm b) x = d.symm b y)
    (hp : ∀ a b, q.form (θ a) (θ b) = p.form a b) :
    actionValue p e α = actionValue q d β := by
  have eq : realizesValue p e α = realizesValue q d β := by
    funext x
    apply propext
    refine ⟨transport_realization θ he hn hp,transport_realization θ.symm ?_ hn' ?_⟩
    · intro g b
      apply (show Function.Injective θ from θ.injective)
      rw [θ.apply_symm_apply,he,θ.apply_symm_apply]
    · intro a b
      simpa using (hp (θ.symm a) (θ.symm b)).symm
  unfold actionValue
  rw [eq]

variable {Z : AlgebraData} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {z : VectorPairing Z L} {l : StrongDual ℂ W ≃ₗᵢ[ℂ] Z}
  {γ : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z)}

def transportCenter
    (he : ∀ g a, θ (α g a) = β g (θ a))
    (hn : ∀ y : Y, ∃ x : X, ∀ a : M, d.symm (θ a) y = e.symm a x)
    (hp : ∀ a b, q.form (θ a) (θ b) = p.form a b)
    (c : CenterRestriction p e α z l γ) : CenterRestriction q d β z l γ where
  incl := (θ : M →⋆ₐ[ℂ] N).comp c.incl
  injective := (show Function.Injective θ from θ.injective).comp c.injective
  image b := by
    constructor
    · rintro ⟨a,rfl⟩ y
      have ha := (c.image (c.incl a)).mp ⟨a,rfl⟩ (θ.symm y)
      change θ (c.incl a) * y = y * θ (c.incl a)
      simpa only [map_mul,θ.apply_symm_apply] using congrArg θ ha.eq
    · intro hb
      have h : ∀ a : M, Commute (θ.symm b) a := by
        intro a
        change θ.symm b * a = a * θ.symm b
        simpa only [map_mul,θ.symm_apply_apply] using congrArg θ.symm (hb (θ a)).eq
      obtain ⟨w,hw⟩ := (c.image _).mpr h
      exact ⟨w,(congrArg θ hw).trans (θ.apply_symm_apply b)⟩
  equivariant g w := (congrArg θ (c.equivariant g w)).trans (he g _)
  pairing a b := (c.pairing a b).trans (hp _ _).symm
  normal y := by
    obtain ⟨x,hx⟩ := hn y
    obtain ⟨w,hw⟩ := c.normal x
    exact ⟨w,fun a => (hx _).trans (hw a)⟩

theorem conjugate_normalized
    (he : ∀ g a, θ (α g a) = β g (θ a))
    (hn : ∀ y : Y, ∃ x : X, ∀ a : M, d.symm (θ a) y = e.symm a x)
    (hn' : ∀ x : X, ∃ y : Y, ∀ b : N, e.symm (θ.symm b) x = d.symm b y)
    (hp : ∀ a b, q.form (θ a) (θ b) = p.form a b)
    (c : CenterRestriction p e α z l γ) :
    normalizedActionValue p e α z l γ c =
      normalizedActionValue q d β z l γ (transportCenter θ he hn hp c) := by
  unfold normalizedActionValue
  rw [conjugate_action_value θ he hn hn' hp]

end
end Entropy
