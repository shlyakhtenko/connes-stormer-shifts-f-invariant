import Entropy.Matrix.NormalRight
import Entropy.Matrix.IndependentSites

namespace Entropy
open MulOpposite VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))
  (m : ModularModel (vnData (normalClosure π)) K)
  (Y : (oppositeData T).carrier →⋆ₐ[ℂ] (L →L[ℂ] L)) {Ω : L}
  (Z : NormalRealization (oppositeChart m π) Y m.ξ Ω)

variable {I G : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

theorem normalRight_block (A : Finset G)
    (j : Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T) (hj : j.range = (S.incl A).range)
    (a : (normalClosure π).toStarSubalgebra) (ha : a.val ∈ sitesJoin (leftSites S π) A) :
    normalRight π m Y Z a ∈ sitesJoin (rightSites S Y b) A := by
  rw [image_block (left_site_image S π) A j hj (π.comp j) rfl,represented_block] at ha
  obtain ⟨u,hu⟩ := ha
  have h : a = normalInclusion π (j u) := Subtype.ext hu.symm
  rw [h,normalRight_local,right_block_join S Y b A j hj,represented_block]
  exact ⟨u.transpose,by change Y (op (j u.transpose.transpose)) = _; rw [Matrix.transpose_transpose]⟩

omit [DecidableEq G] in
theorem normalRight_unit (x : G) (i k : I)
    (a : (normalClosure π).toStarSubalgebra)
    (ha : a.val = π (S.site x (b (Matrix.single i k 1)))) :
    normalRight π m Y Z a = siteUnit (transposedBlock Y ((S.site x).comp
      (StarAlgHomClass.toStarAlgHom (R := ℂ) b))) k i := by
  rw [show a = normalInclusion π (S.site x (b (Matrix.single i k 1))) from Subtype.ext ha,
    normalRight_local]
  change _ = Y (op (S.site x (b (Matrix.single k i (1 : ℂ)).transpose)))
  rw [Matrix.transpose_single]

variable [Nonempty I] [Nontrivial T]
include Z in
theorem right_pair_state (ω : T →L[ℂ] ℂ) (q : I → ℂ)
    (hω : ∀ a, ⟪m.ξ,π a m.ξ⟫_ℂ = ω a)
    (hp : ∀ A (i k : Config A I),
      ω (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
        if i = k then configMass q i else 0)
    (x y : G) (hxy : x ≠ y) (a c : S.base) :
    ⟪Ω,(Y (op (S.site x a)) * Y (op (S.site y c))) Ω⟫_ℂ =
      ⟪Ω,Y (op (S.site x a)) Ω⟫_ℂ * ⟪Ω,Y (op (S.site y c)) Ω⟫_ℂ := by
  have h (u : T) : ⟪Ω,Y (op u) Ω⟫_ℂ = ω u := by
    rw [← Z.local_eq]
    exact (Z.state _).trans ((opposite_chart_state m π u).trans (hω u))
  have h₁ (g : G) (v : S.base) : S.site g v ∈ (S.incl {g}).range := by
    rw [S.generated]
    apply StarAlgebra.mem_adjoin_of_mem
    exact Set.mem_iUnion₂.mpr ⟨g,by simp,v,rfl⟩
  rw [← map_mul Y]
  change ⟪Ω,Y (op (S.site y c * S.site x a)) Ω⟫_ℂ = _
  rw [h,h,h,mul_comm]
  exact independent_blocks S b ω q hp (by simp [Ne.symm hxy]) (h₁ y c) (h₁ x a)

end
end Entropy
