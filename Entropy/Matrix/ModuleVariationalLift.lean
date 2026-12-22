import Entropy.Matrix.ModuleVariationalRestriction
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {H K F ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem module_induced_masa
    (A : VonNeumannAlgebra H) (M : VonNeumannAlgebra K) (j : H →ₗᵢ[ℂ] K)
    (hi : ∀ x ∈ A, ∃ y ∈ M, ∀ a, y (j a) = j (x a))
    (he : ∀ y ∈ M, ∃ x ∈ A, ∀ a b, ⟪j a,y (j b)⟫_ℂ = ⟪a,x b⟫_ℂ)
    (hd : DenseRange (inducedSum A.commutant (moduleColumns M j) 1))
    (B : VonNeumannAlgebra F) (ξ : F)
    (ht : ∀ a ∈ B, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen B ξ t x →
      vecForm ξ (a*x) = vecForm ξ (x*a)) → a ∈ stateCentralizer B ξ)
    (V : ι → F →L[ℂ] K) (hV : ∀ z, ∑ i, V i ((V i).adjoint z) = z)
    (hc : ∀ i l, (V i).adjoint.comp (V l) ∈ stateCentralizer B ξ)
    (hentry : ∀ y ∈ M.commutant, ∀ i l, frameEntry V i l y ∈ B)
    (hblock : ∀ x ∈ B, ∀ i l, frameBlock V i l x ∈ M.commutant)
    (hl : ∀ i z, z ∈ vectorOrbit (stateCentralizer B ξ) ξ → V i z ∈ j.range)
    (hr : ∀ i z, z ∈ j.range → (V i).adjoint z ∈ vectorOrbit (stateCentralizer B ξ) ξ)
    {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {I : J → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (P : ∀ k, LabelPartition (I k) (operatorData H))
    (C : VonNeumannAlgebra H) (hp : sSup (range (fun k => partitionAlgebra (P k))) = C)
    (hm : Monotone (fun k => partitionAlgebra (P k)))
    (hs : C ≤ A.commutant) (hab : C ≤ C.commutant)
    (hmax : ∀ x ∈ A.commutant, x ∈ C.commutant → x ∈ C) :
    ∃ Q : ∀ k, LabelPartition (I k) (operatorData K),
      (∀ k r a, projectionAtom (Q k) r (j a) = j (projectionAtom (P k) r a)) ∧
      Monotone (fun k => partitionAlgebra (Q k)) ∧
      let D := sSup (range (fun k => partitionAlgebra (Q k)))
      D = (D ⊔ M).commutant := by
  obtain ⟨ρ,hinj,hρ,hj,_,hu⟩ := module_induce_commutant A M j he hd
  have hP (k) : partitionAlgebra (P k) ≤ A.commutant := by
    apply le_trans _ hs
    rw [← hp]
    exact le_sSup (mem_range_self k)
  let Q := fun k => moduleLiftPartition A.commutant ρ (P k) (hP k)
  let D := sSup (range (fun k => partitionAlgebra (Q k)))
  have hw (x : A.commutant.toStarSubalgebra) (y : M.toStarSubalgebra) (a : H) :
      ρ x (moduleColumns M j y a) = moduleColumns M j y (x.val a) := by
    change (ρ x * y.val) (j a) = y.val (j (x.val a))
    rw [← mem_commutant_iff.mp (hρ x) _ y.property,ContinuousLinearMap.mul_apply,hj]
  have hQ (k) (r : I k) (a) : projectionAtom (Q k) r (j a) = j (projectionAtom (P k) r a) :=
    hj ⟨_,hP k (partition_mem _ r)⟩ a
  have hmono := module_lift_refines A.commutant ρ P hP _ hd hw hm
  have hsub : D ≤ M.commutant := by
    apply sSup_le
    rintro _ ⟨k,rfl⟩
    exact partition_le _ (fun i => hρ ⟨_,hP k (partition_mem _ i)⟩)
  have hcomm : D ≤ D.commutant := module_lift_abelian A.commutant ρ P hP C hp hab
  refine ⟨Q,hQ,hmono,le_antisymm (vn_commute_flip (sup_le (vn_commute_flip hcomm)
    (vn_commute_flip hsub))) ?_⟩
  intro x hx
  have hx' : x ∈ M.commutant := vn_commute_mono (show M ≤ D ⊔ M from le_sup_right) hx
  have hx'' : x ∈ D.commutant := vn_commute_mono (show D ≤ D ⊔ M from le_sup_left) hx
  refine module_frame_masa B ξ M.commutant V hV hc hentry hblock ht Q D rfl hmono hsub ?_ ?_ x hx' hx''
  · intro y hy
    apply (module_frame_orbit B ξ ht V hV j.range hl hr y (hentry y (hsub hy))).mpr
    exact module_label_range j Q D rfl (fun k i a => ⟨_,(hQ k i a).symm⟩) y hy
  intro y hy hy' hy''
  obtain ⟨a,ha⟩ := module_restrict_commutant A M j hi hy
    ((module_frame_orbit B ξ ht V hV j.range hl hr y (hentry y hy)).mp hy')
  rw [hu a y hy ha] at hy'' ⊢
  exact module_lift_maximal A.commutant ρ P hP C hp _ hd hw hinj hmax a hy''
end
end Entropy
