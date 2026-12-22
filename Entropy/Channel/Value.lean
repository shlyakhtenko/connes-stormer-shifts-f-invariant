import Entropy.Matrix.Compatible

namespace Entropy
noncomputable section
open scoped Classical
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (p : VectorPairing M H) (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
local notation "D" => Finset (FreeGroup ι)

def realizesValue (x : EReal) : Prop :=
  ∃ (T : AlgebraData) (S : TensorSystem (FreeGroup ι) T) (φ : Channel T M)
    (δ : D → Type) (_ : ∀ A, Fintype (δ A)) (_ : ∀ A, DecidableEq (δ A))
    (_ : ∀ A, Nonempty (δ A)) (_ : Subsingleton (δ ∅))
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (δ A))
    (u : ChannelFamily M δ), Generating e S α φ ∧
      (∀ A, u.ch A = projectedRestriction S r φ A) ∧
      (∀ g, Translates u (Equiv.mulLeft g) (α g)) ∧
      channelValue (fun A => matrixSiteEntropy p (u.ch A))
        (fun A => sInf (matrixTestValues p (u.ch A))) = some x

def actionValue : Option EReal :=
  if h : ∃ x, realizesValue p e α x then some h.choose else none

omit [CompleteSpace X] in
theorem actionValue_none :
    actionValue p e α = none ↔ ¬ ∃ x, realizesValue p e α x := by
  unfold actionValue
  split <;> simp_all

theorem realized_unique
    (hp : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (symm : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x)
    {x y : EReal} (hx : realizesValue p e α x) (hy : realizesValue p e α y) : x = y := by
  obtain ⟨T,S,φ,δ,fd,dd,nd,sd,r,u,hφ,hu,tu,h⟩ := hx
  obtain ⟨T',S',ψ,δ',fd',dd',nd',sd',r',v,hψ,hv,tv,h'⟩ := hy
  simp only [hu,channelValue] at h
  simp only [hv,channelValue] at h'
  split at h <;> try contradiction
  next ha =>
    split at h' <;> try contradiction
    next hb =>
      have he := compatible_independence p e α S S' r r' φ ψ u v hu hv tu tv hp symm hn
        hφ hψ ha hb (MulEquiv.refl _) (MulEquiv.refl _)
      have hs : basisShift (MulEquiv.refl (FreeGroup ι)) = shift := rfl
      simp only [hs,basisInf_shift] at he
      exact (Option.some.inj h).symm.trans (he.trans (Option.some.inj h'))

theorem actionValue_eq
    (hp : ∀ g a b, p.form (α g a) (α g b) = p.form a b)
    (symm : ∀ a b, p.form a b = p.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x)
    {x : EReal} (hx : realizesValue p e α x) : actionValue p e α = some x := by
  have h : ∃ z, realizesValue p e α z := ⟨x,hx⟩
  rw [actionValue,dif_pos h,realized_unique p e α hp symm hn h.choose_spec hx]

variable {Z : AlgebraData} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (q : VectorPairing Z K) (d : StrongDual ℂ Y ≃ₗᵢ[ℂ] Z)
  (β : FreeGroup ι →* (Z ≃⋆ₐ[ℂ] Z))

structure CenterRestriction where
  incl : Z →⋆ₐ[ℂ] M
  injective : Function.Injective incl
  image : ∀ a : M, a ∈ Set.range incl ↔ ∀ b : M, Commute a b
  equivariant : ∀ g z, incl (β g z) = α g (incl z)
  pairing : ∀ z w, q.form z w = p.form (incl z) (incl w)
  normal : ∀ x : X, ∃ y : Y, ∀ z, e.symm (incl z) x = d.symm z y

def normalizedActionValue (_ : CenterRestriction p e α q d β) :=
  normalizeCenter (actionValue p e α) (actionValue q d β)

def wholeCenter (hc : ∀ a b : M, Commute a b) : CenterRestriction p e α p e α where
  incl := StarAlgHom.id ℂ M
  injective := Function.injective_id
  image := fun a => ⟨fun _ => hc a,fun _ => ⟨a,rfl⟩⟩
  equivariant _ _ := rfl
  pairing _ _ := rfl
  normal x := ⟨x,fun _ => rfl⟩

omit [CompleteSpace X] in
theorem normalized_commutative (hc : ∀ a b : M, Commute a b) :
    normalizedActionValue p e α p e α (wholeCenter p e α hc) = actionValue p e α :=
  normalize_same _

end
end Entropy
