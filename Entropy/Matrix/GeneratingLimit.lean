import Entropy.Matrix.MatrixLimit

namespace Entropy
open Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {G : Type} [Group G] {T M : AlgebraData} (S : TensorSystem G T)

def includeBlock {U V : Finset G} (h : U ⊆ V) : S.block U →⋆ₐ[ℂ] S.block V :=
  (StarAlgHomClass.toStarAlgHom (R := ℂ) (StarAlgEquiv.ofInjective (S.incl V) (S.embeds V)).symm).comp
    ((StarSubalgebra.inclusion (block_inclusion S h)).comp (S.incl U).rangeRestrict)

theorem includeBlock_apply {U V : Finset G} (h : U ⊆ V) (x : S.block U) :
    S.incl V (includeBlock S h x) = S.incl U x := by
  let e := StarAlgEquiv.ofInjective (S.incl V) (S.embeds V)
  let y := StarSubalgebra.inclusion (block_inclusion S h) ((S.incl U).rangeRestrict x)
  exact congrArg Subtype.val (e.apply_symm_apply y)

theorem channel_ext {A B : AlgebraData} {u v : Channel A B}
    (h : ∀ x, u x = v x) : u = v := by
  have he : u.cp = v.cp := DFunLike.ext _ _ h
  cases u
  cases v
  congr

def matrixBlock (ι : Type) [Fintype ι] [DecidableEq ι] : Block where
  toAlgebraData := fullMatrix ι
  finite := inferInstanceAs (FiniteDimensional ℂ (Matrix ι ι ℂ))

variable {δ : Finset G → Type} [∀ U, Fintype (δ U)] [∀ U, DecidableEq (δ U)]
  (c : ∀ U, Matrix (δ U) (δ U) ℂ ≃⋆ₐ[ℂ] S.block U) (φ : Channel T M)

def matrixRestriction (U : Finset G) : Channel (fullMatrix (δ U)) M :=
  (restrictChannel S φ U).comp (homChannel (c U))

theorem matrix_nested (U V : Finset G) (h : U ≤ V) :
    ∃ w : MatrixChannel (δ U) (δ V),
      (matrixRestriction S c φ V).comp w = matrixRestriction S c φ U := by
  refine ⟨homChannel ((StarAlgHomClass.toStarAlgHom (R := ℂ) (c V).symm).comp
    ((includeBlock S h).comp (c U))),?_⟩
  apply channel_ext
  intro x
  change φ (S.incl V (c V ((c V).symm (includeBlock S h (c U x))))) = φ (S.incl U (c U x))
  rw [StarAlgEquiv.apply_symm_apply,includeBlock_apply]

variable [∀ U, Nonempty (δ U)] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem generating_matrix_limit (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
    (α : G →* (M ≃⋆ₐ[ℂ] M)) (hg : Generating e S α φ)
    (p : VectorPairing M H) (u : Channel (fullMatrix ι) M)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x) :
    Tendsto (fun U => conditionalEntropy (jointDensity p u (matrixRestriction S c φ U)))
      atTop (𝓝 (sInf (matrixTestValues p u))) := by
  classical
  apply matrix_test_limit p u _ (matrix_nested S c φ)
  intro γ fg dg ng w
  obtain ⟨I,ord,ne,q,hq⟩ := ((generating_iff_net e S α φ).mp hg).2 (matrixBlock γ) w
  let z (k : I) : MatrixChannel γ (δ (q k).1) :=
    (homChannel (A := (S.block (q k).1).toAlgebraData) (B := fullMatrix (δ (q k).1))
      (c (q k).1).symm).comp (q k).2
  refine ⟨I,atTop,fun k => (q k).1,z,inferInstance,?_⟩
  intro A B
  obtain ⟨x,hx⟩ := hn (u A)
  simp only [hx]
  have he (k : I) : matrixRestriction S c φ (q k).1 (z k B) =
      φ (S.incl (q k).1 ((q k).2 B)) := by
    change φ (S.incl (q k).1 (c _ ((c _).symm ((q k).2 B)))) = _
    rw [StarAlgEquiv.apply_symm_apply]
  simp_rw [he]
  exact hq B x

end
end Entropy
