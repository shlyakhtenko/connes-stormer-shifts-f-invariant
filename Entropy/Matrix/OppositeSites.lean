import Entropy.Matrix.ChartSites

namespace Entropy
open Matrix MulOpposite VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {T : AlgebraData} (S : TensorSystem G T)
  (X : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (H →L[ℂ] H))
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

omit [DecidableEq G] in
theorem left_site_image : SiteImage S X (leftSites S X) :=
  ⟨fun N => ⟨N.toStarSubalgebra.comap X,fun _ => Iff.rfl⟩,
    fun i x => finite_representation_closed (M := S.base.toAlgebraData) (X.comp (S.site i)) x⟩

def rightSites (i : G) := representedBlock (transposedBlock Y
  ((S.site i).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) b)))

omit [DecidableEq G] in
theorem right_site_image : SiteImage S (fun a => Y (op a)) (rightSites S Y b) := by
  refine ⟨fun N => ⟨rightPull Y N,fun _ => Iff.rfl⟩,?_⟩
  intro i x
  rw [rightSites,represented_block]
  constructor
  · rintro ⟨E,rfl⟩
    exact ⟨b Eᵀ,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨(b.symm a)ᵀ,?_⟩
    change Y (op (S.site i (b (b.symm a)ᵀᵀ))) = _
    rw [transpose_transpose,b.apply_symm_apply]

omit [DecidableEq G] in
theorem right_commuting (i k : G) (h : i ≠ k) :
    rightSites S Y b i ≤ (rightSites S Y b k).commutant := by
  intro x hx
  apply mem_commutant_iff.mpr
  intro y hy
  obtain ⟨a,rfl⟩ := ((right_site_image S Y b).local_range i x).mp hx
  obtain ⟨c,rfl⟩ := ((right_site_image S Y b).local_range k y).mp hy
  have hm : Commute (op (S.site k c) : (oppositeData T).carrier) (op (S.site i a)) :=
    congrArg op (S.commute i k h a c).eq
  exact (hm.map Y).eq

omit [DecidableEq G] in
theorem image_covariance {F : T → (H →L[ℂ] H)} {W : G → VonNeumannAlgebra H}
    (h : SiteImage S F W) (g : G) (U : H ≃ₗᵢ[ℂ] H)
    (hu : ∀ a, U.conjStarAlgEquiv (F a) = F (S.shift g a)) (i : G) :
    carriesVN U.conjStarAlgEquiv (W i) (W (g*i)) := by
  intro x
  rw [h.local_range,h.local_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,by rw [hu,S.shifted]⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,U.conjStarAlgEquiv.injective ((hu (S.site i a)).trans
      ((congrArg F (S.shifted g i a)).trans ha))⟩

theorem right_block_join (A : Finset G)
    (j : Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T) (hj : j.range = (S.incl A).range) :
    sitesJoin (rightSites S Y b) A = representedBlock (transposedBlock Y j) := by
  apply image_block (right_site_image S Y b) A j hj
  ext x
  constructor
  · rintro ⟨E,rfl⟩
    exact ⟨Eᵀ,rfl⟩
  · rintro ⟨E,rfl⟩
    refine ⟨Eᵀ,?_⟩
    change Y (op (j Eᵀᵀ)) = Y (op (j E))
    rw [transpose_transpose]

end
end Entropy
