import Entropy.Matrix.ProductGNS
import Entropy.Matrix.ProductInvariant

namespace Entropy
open MeasureTheory UniformSpace
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {M : AlgebraData} (f : M →ₚ[ℂ] ℂ)
  (θ : M ≃⋆ₐ[ℂ] M) (hi : ∀ x, f (θ x) = f x)

include hi in
theorem pre_shift_norm (v : f.PreGNS) :
    ‖f.toPreGNS (θ (f.ofPreGNS v))‖ = ‖v‖ := by
  rw [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.preGNS_norm_def]
  change Real.sqrt (f (star (θ (f.ofPreGNS v)) * θ (f.ofPreGNS v))).re = _
  rw [← map_star,← map_mul,hi]

def shiftOperator : f.GNS →L[ℂ] f.GNS :=
  let L := f.toPreGNS.toLinearMap.comp (θ.toAlgEquiv.toLinearEquiv.toLinearMap.comp f.ofPreGNS.toLinearMap)
  (L.mkContinuous 1 (fun v => by rw [one_mul]; exact (pre_shift_norm f θ hi v).le)).completion

theorem shiftOperator_apply (a : M) :
    shiftOperator f θ hi (f.toPreGNS a : f.GNS) = (f.toPreGNS (θ a) : f.GNS) := by
  simp [shiftOperator]

theorem shiftOperator_norm (v : f.GNS) : ‖shiftOperator f θ hi v‖ = ‖v‖ := by
  induction v using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih v =>
    obtain ⟨a,rfl⟩ := f.toPreGNS.surjective v
    rw [shiftOperator_apply,Completion.norm_coe,Completion.norm_coe]
    exact pre_shift_norm f θ hi (f.toPreGNS a)

theorem shiftOperator_intertwines (a : M) (v : f.GNS) :
    shiftOperator f θ hi (f.gnsStarAlgHom a v) =
      f.gnsStarAlgHom (θ a) (shiftOperator f θ hi v) := by
  induction v using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih v =>
    obtain ⟨b,rfl⟩ := f.toPreGNS.surjective v
    have he (x y : M) : f.gnsStarAlgHom x (f.toPreGNS y : f.GNS) =
        (f.toPreGNS (x * y) : f.GNS) := by
      rw [← cyclic_apply,← cyclic_apply,map_mul]
      rfl
    rw [he,shiftOperator_apply,shiftOperator_apply,he,map_mul]

variable {G : Type} [Group G] (α : G →* (M ≃⋆ₐ[ℂ] M))
  (hinv : ∀ g x, f (α g x) = f x)

theorem shiftOperator_mul (g h : G) (v : f.GNS) :
    shiftOperator f (α (g*h)) (hinv (g*h)) v =
      shiftOperator f (α g) (hinv g) (shiftOperator f (α h) (hinv h) v) := by
  induction v using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih v =>
    obtain ⟨a,rfl⟩ := f.toPreGNS.surjective v
    rw [shiftOperator_apply,shiftOperator_apply,shiftOperator_apply,map_mul]
    rfl

theorem shiftOperator_one (v : f.GNS) :
    shiftOperator f (α 1) (hinv 1) v = v := by
  induction v using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih v =>
    obtain ⟨a,rfl⟩ := f.toPreGNS.surjective v
    rw [shiftOperator_apply,map_one]
    rfl

def cyclicShift : G →* (f.GNS ≃ₗᵢ[ℂ] f.GNS) where
  toFun g := {
    toLinearEquiv := {
      toLinearMap := (shiftOperator f (α g) (hinv g)).toLinearMap
      invFun := shiftOperator f (α g⁻¹) (hinv g⁻¹)
      left_inv v := (shiftOperator_mul f α hinv g⁻¹ g v).symm.trans
        (by simp only [inv_mul_cancel]; exact shiftOperator_one f α hinv v)
      right_inv v := (shiftOperator_mul f α hinv g g⁻¹ v).symm.trans
        (by simp only [mul_inv_cancel]; exact shiftOperator_one f α hinv v) }
    norm_map' := shiftOperator_norm f (α g) (hinv g) }
  map_one' := by
    apply LinearIsometryEquiv.ext
    exact shiftOperator_one f α hinv
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    exact shiftOperator_mul f α hinv g h

theorem cyclicShift_fixed (g : G) :
    cyclicShift f α hinv g (cyclicVector f) = cyclicVector f := by
  change shiftOperator f (α g) (hinv g) (f.toPreGNS 1 : f.GNS) = _
  rw [shiftOperator_apply,map_one]
  rfl

theorem cyclicShift_covariant (g : G) (a : M) :
    (cyclicShift f α hinv g).conjStarAlgEquiv (f.gnsStarAlgHom a) =
      f.gnsStarAlgHom (α g a) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have h (w : f.GNS) : cyclicShift f α hinv g (f.gnsStarAlgHom a w) =
      f.gnsStarAlgHom (α g a) (cyclicShift f α hinv g w) :=
    shiftOperator_intertwines f (α g) (hinv g) a w
  rw [h,LinearIsometryEquiv.apply_symm_apply]

variable {I : Type} [DecidableEq I] [Fintype I] [Nonempty I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν] [DecidableEq G]

theorem product_shift_implemented (G : Type) [Group G] [DecidableEq G] :
    let p := matrixProductState ν G
    let β := innerAction (T := waveAlgebra (G → I)) waveSite (waveAction G I) wave_covariant
    ∃ U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS), (∀ g, U g (cyclicVector p) = cyclicVector p) ∧
      ∀ g a, (U g).conjStarAlgEquiv (p.gnsStarAlgHom a) = p.gnsStarAlgHom (β g a) := by
  intro p β
  let γ : G →* (infiniteMatrixAlgebra G I ≃⋆ₐ[ℂ] infiniteMatrixAlgebra G I) := β
  have hi' : ∀ g x, p (γ g x) = p x := productFunctional_invariant ν
  exact ⟨cyclicShift p γ hi',cyclicShift_fixed p γ hi',cyclicShift_covariant p γ hi'⟩

end
end Entropy
namespace Entropy
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : AlgebraData} (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))

def representationCommutant : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (π.range : Set (H →L[ℂ] H))
  centralizer_centralizer' := by simp

def normalClosure := (representationCommutant π).commutant

theorem commutant_iff (a : H →L[ℂ] H) :
    a ∈ representationCommutant π ↔ ∀ x, π x * a = a * π x := by
  change a ∈ StarSubalgebra.centralizer ℂ (π.range : Set (H →L[ℂ] H)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h x
    exact (h (π x) ⟨x,rfl⟩).1
  · rintro h _ ⟨x,rfl⟩
    exact ⟨h x, by simpa only [map_star] using h (star x)⟩

theorem normalClosure_contains (x : M) : π x ∈ normalClosure π := by
  change π x ∈ ((representationCommutant π).commutant : Set (H →L[ℂ] H))
  rw [VonNeumannAlgebra.coe_commutant,Set.mem_centralizer_iff]
  intro a ha
  exact ((commutant_iff π a).mp ha x).symm

def normalInclusion : M →⋆ₐ[ℂ] (normalClosure π).toStarSubalgebra :=
  π.codRestrict _ (normalClosure_contains π)

theorem normalClosure_stable (θ : M ≃⋆ₐ[ℂ] M) (u : H ≃ₗᵢ[ℂ] H)
    (hu : ∀ x, u.conjStarAlgEquiv (π x) = π (θ x))
    (a : H →L[ℂ] H) (ha : a ∈ normalClosure π) :
    u.conjStarAlgEquiv a ∈ normalClosure π := by
  change a ∈ ((representationCommutant π).commutant : Set (H →L[ℂ] H)) at ha
  change _ ∈ ((representationCommutant π).commutant : Set (H →L[ℂ] H))
  rw [VonNeumannAlgebra.coe_commutant,Set.mem_centralizer_iff] at ha ⊢
  intro b hb
  have h : u.conjStarAlgEquiv.symm b ∈ representationCommutant π := by
    apply (commutant_iff π _).mpr
    intro x
    have e := (commutant_iff π b).mp hb (θ x)
    rw [← hu] at e
    simpa only [map_mul,StarAlgEquiv.symm_apply_apply] using congrArg u.conjStarAlgEquiv.symm e
  simpa only [map_mul,StarAlgEquiv.apply_symm_apply] using
    congrArg u.conjStarAlgEquiv (ha _ h)

end
end Entropy
namespace Entropy
open MeasureTheory
variable {I : Type} [DecidableEq I] [Fintype I] [Nonempty I] [MeasurableSpace I]
  [MeasurableSingletonClass I] (ν : Measure I) [IsProbabilityMeasure ν]

theorem matrix_product_normal_shift (G : Type) [Group G] [DecidableEq G] :
    let p := matrixProductState ν G
    let β := innerAction (T := waveAlgebra (G → I)) waveSite (waveAction G I) wave_covariant
    ∃ U : G →* (p.GNS ≃ₗᵢ[ℂ] p.GNS), (∀ g, U g (cyclicVector p) = cyclicVector p) ∧
      (∀ g a, (U g).conjStarAlgEquiv (p.gnsStarAlgHom a) = p.gnsStarAlgHom (β g a)) ∧
      ∀ g a, a ∈ normalClosure (M := infiniteMatrixAlgebra G I) p.gnsStarAlgHom ↔
        (U g).conjStarAlgEquiv a ∈ normalClosure (M := infiniteMatrixAlgebra G I) p.gnsStarAlgHom := by
  intro p β
  obtain ⟨U,h₁,h₂⟩ := product_shift_implemented ν G
  let γ : G →* (infiniteMatrixAlgebra G I ≃⋆ₐ[ℂ] infiniteMatrixAlgebra G I) := β
  have h (g : G) := normalClosure_stable (M := infiniteMatrixAlgebra G I)
    p.gnsStarAlgHom (γ g) (U g) (h₂ g)
  refine ⟨U,h₁,h₂,fun g a => ⟨h g a,fun ha => ?_⟩⟩
  have he := h g⁻¹ _ ha
  rw [map_inv] at he
  change (U g).conjStarAlgEquiv.symm ((U g).conjStarAlgEquiv a) ∈ _ at he
  rwa [StarAlgEquiv.symm_apply_apply] at he

end Entropy
