import Entropy.Matrix.GeneratingLimit

namespace Entropy
open Filter Topology
noncomputable section

/-- Matrix coordinates with a channel projecting onto the finite block. -/
structure MatrixRetract (A : AlgebraData) (ι : Type) [Fintype ι] [DecidableEq ι] where
  project : Channel (fullMatrix ι) A
  embed : Channel A (fullMatrix ι)
  retract : ∀ x, project (embed x) = x

variable {G : Type} [Group G] {T M : AlgebraData} (S : TensorSystem G T)
  {δ : Finset G → Type} [∀ U, Fintype (δ U)] [∀ U, DecidableEq (δ U)]
  (r : ∀ U, MatrixRetract (S.block U).toAlgebraData (δ U)) (φ : Channel T M)

def projectedRestriction (U : Finset G) : Channel (fullMatrix (δ U)) M :=
  (restrictChannel S φ U).comp (r U).project

theorem projected_nested (U V : Finset G) (h : U ≤ V) :
    ∃ w : MatrixChannel (δ U) (δ V),
      (projectedRestriction S r φ V).comp w = projectedRestriction S r φ U := by
  let inc : Channel (S.block U).toAlgebraData (S.block V).toAlgebraData :=
    homChannel (includeBlock S h)
  refine ⟨(r V).embed.comp (inc.comp (r U).project),?_⟩
  apply channel_ext
  intro x
  change φ (S.incl V ((r V).project ((r V).embed (includeBlock S h ((r U).project x))))) =
    φ (S.incl U ((r U).project x))
  rw [(r V).retract,includeBlock_apply]

variable [∀ U, Nonempty (δ U)] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem generating_projected_limit (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
    (α : G →* (M ≃⋆ₐ[ℂ] M)) (hg : Generating e S α φ)
    (p : VectorPairing M H) (u : Channel (fullMatrix ι) M)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, p.form a b = e.symm b x) :
    Tendsto (fun U => conditionalEntropy (jointDensity p u (projectedRestriction S r φ U)))
      atTop (𝓝 (sInf (matrixTestValues p u))) := by
  classical
  apply matrix_test_limit p u _ (projected_nested S r φ)
  intro γ fg dg ng w
  obtain ⟨I,ord,ne,q,hq⟩ := ((generating_iff_net e S α φ).mp hg).2 (matrixBlock γ) w
  let z (k : I) : MatrixChannel γ (δ (q k).1) :=
    (r (q k).1).embed.comp (q k).2
  refine ⟨I,atTop,fun k => (q k).1,z,inferInstance,?_⟩
  intro A B
  obtain ⟨x,hx⟩ := hn (u A)
  simp only [hx]
  have he (k : I) : projectedRestriction S r φ (q k).1 (z k B) =
      φ (S.incl (q k).1 ((q k).2 B)) := by
    change φ (S.incl (q k).1 ((r (q k).1).project ((r (q k).1).embed ((q k).2 B)))) = _
    rw [(r (q k).1).retract]
  simp_rw [he]
  exact hq B x

variable {A : AlgebraData} {β γ : Type} [Fintype β] [DecidableEq β] [Nonempty β]
  [Fintype γ] [DecidableEq γ] [Nonempty γ]
  (p : VectorPairing M H) (u : Channel (fullMatrix ι) M)

theorem retract_comparison (a : MatrixRetract A β) (b : MatrixRetract A γ)
    (w : Channel A M) :
    conditionalEntropy (jointDensity p u (w.comp a.project)) ≤
      conditionalEntropy (jointDensity p u (w.comp b.project)) := by
  have e : (w.comp a.project).comp (a.embed.comp b.project) = w.comp b.project := by
    apply channel_ext
    intro x
    exact congrArg w.cp (a.retract (b.project x))
  simpa only [e] using pairing_processing p u (w.comp a.project) (a.embed.comp b.project)

theorem retract_independence (a : MatrixRetract A β) (b : MatrixRetract A γ)
    (w : Channel A M) :
    conditionalEntropy (jointDensity p u (w.comp a.project)) =
      conditionalEntropy (jointDensity p u (w.comp b.project)) :=
  le_antisymm (retract_comparison p u a b w) (retract_comparison p u b a w)

end
end Entropy
