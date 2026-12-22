import Entropy.Matrix.ModuleVariationalClass
import Entropy.Matrix.FaithfulVector
import Entropy.Matrix.NormalShift
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] vpGroup vpSpace
variable {F ι I : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I]
local notation "G" => FreeGroup ι

theorem module_diagonal_admissible (hr : 1 ≤ Fintype.card ι)
    (N : VonNeumannAlgebra F) (ξ : F) (hξ : ⟪ξ,ξ⟫_ℂ = 1)
    (hsep : ∀ x ∈ N, x ξ = 0 → x = 0)
    (htr : ∀ x ∈ N, ∀ y ∈ N, vecForm ξ (x*y) = vecForm ξ (y*x))
    (V : G →* (F ≃ₗᵢ[ℂ] F)) (hv : ∀ g, V g ξ = ξ)
    (herg : ∀ x ∈ N, (∀ g, (V g).conjStarAlgEquiv x = x) →
      ∃ c : ℂ, x = c • (1 : F →L[ℂ] F))
    (α : G →* (vnData N ≃⋆ₐ[ℂ] vnData N))
    (hα : ∀ g (a : N.toStarSubalgebra), (α g a : N.toStarSubalgebra).val =
      (V g).conjStarAlgEquiv a.val)
    (P : OrbitPartition α I)
    (hg : generatesMASA α (fun a : N.toStarSubalgebra => vecForm ξ a.val) P) :
    ∃ p : ModuleStatistics ι, moduleAdmissible N ξ V p ∧ p.2.2 = 1 ∧
      f p.1 = orbitRate α (fun a : N.toStarSubalgebra => vecForm ξ a.val) P := by
  let s := faithfulVector N ξ hξ hsep
  let H := s.ρ.GNS
  let ρ := s.ρ.gnsStarAlgHom
  let A := normalClosure (M := vnData N) ρ
  let Ω := cyclicVector (M := vnData N) s.ρ
  have hΩ : ‖Ω‖ = 1 := by
    have h : ‖Ω‖^2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ),s.norm]; rfl
    nlinarith [norm_nonneg Ω]
  have hInv (g) (a : vnData N) : s.ρ (α g a) = s.ρ a := by
    let b : N.toStarSubalgebra := a
    change ⟪ξ,(α g b : N.toStarSubalgebra).val ξ⟫_ℂ = ⟪ξ,b.val ξ⟫_ℂ
    rw [hα,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show (V g).symm ξ = ξ from (V g).symm_apply_eq.mpr (hv g).symm]
    exact (congrArg (fun w => ⟪w,V g (b.val ξ)⟫_ℂ) (hv g).symm).trans
      ((V g).inner_map_map ξ _)
  let U := cyclicShift (M := vnData N) s.ρ α hInv
  have hu (g) : U g Ω = Ω := cyclicShift_fixed (M := vnData N) s.ρ α hInv g
  have hc (g a) : (U g).conjStarAlgEquiv (ρ a) = ρ (α g a) :=
    cyclicShift_covariant (M := vnData N) s.ρ α hInv g a
  have ho (x) (hx : x ∈ A) : ∃ a, ρ a = x := by
    obtain ⟨a,ha⟩ := s.equiv.surjective ⟨x,hx⟩
    exact ⟨a,(s.equiv_apply _).symm.trans (congrArg Subtype.val ha)⟩
  have hi : Function.Injective ρ := gns_faithful N s.ρ s.faithful
  have he (a : N.toStarSubalgebra) : vecForm Ω (ρ a) = vecForm ξ a.val := by
    rw [show ρ a = (s.equiv a).val from (s.equiv_apply a).symm]
    exact s.vector_eq a
  have ht (x) (hx : x ∈ A) (y) (hy : y ∈ A) : vecForm Ω (x*y) = vecForm Ω (y*x) := by
    obtain ⟨a,rfl⟩ := ho x hx
    obtain ⟨b,rfl⟩ := ho y hy
    rw [← map_mul,← map_mul,he,he]
    exact htr _ (show N.toStarSubalgebra from a).property _ (show N.toStarSubalgebra from b).property
  have her (x) (hx : x ∈ A) (h : ∀ g, (U g).conjStarAlgEquiv x = x) :
      ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) := by
    obtain ⟨a,rfl⟩ := ho x hx
    let b : N.toStarSubalgebra := a
    obtain ⟨c,e⟩ := herg b.val b.property (fun g => by
      rw [← hα]
      exact congrArg (fun z : N.toStarSubalgebra => z.val) (hi ((hc g a).symm.trans (h g))))
    have e' : a = c • (1 : vnData N) := Subtype.ext e
    exact ⟨c,by rw [e',map_smul,map_one]⟩
  have hfun : (fun a => vecForm Ω (ρ a)) = (fun a : N.toStarSubalgebra => vecForm ξ a.val) :=
    funext he
  rw [← hfun] at hg ⊢
  obtain ⟨Q,hm,hf⟩ := module_standard_diagonal A Ω hΩ s.cyclic ht U hu her ρ
    (normalClosure_contains (M := vnData N) ρ) hi ho α hc P hg
  let B := orbitBlock (moduleAction U) Q
  let C := sSup (range (fun k => partitionAlgebra (B k)))
  have hn (z) (_ : z ∈ A.commutant) :
      moduleVectorTrace Ω ((vectorOrbit A Ω).starProjection*z) = (vecForm Ω z).re := by
    rw [module_standard_projection A Ω s.cyclic,one_mul]; rfl
  have hmon : Monotone (fun k => partitionAlgebra (B k)) :=
    left_refines (M := operatorData H) (StarAlgHom.id ℂ (H →L[ℂ] H)) (moduleAction U) Q
  obtain ⟨d,hd,_⟩ := module_dimension_araki A Ω hr B C hmon rfl _ _ U ht hn hm
  refine ⟨(fun k => spectralSum (branchMass (B k) Ω),d,1),?_,rfl,hf⟩
  refine ⟨H,inferInstance,inferInstance,inferInstance,A,C,Ω,U,s.equiv.symm,I,
    inferInstance,inferInstance,Q,moduleVectorTrace Ω,hΩ,?_,?_,hu,?_,rfl,hn,hm,rfl,hd⟩
  · refine Dense.mono ?_ s.cyclic
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨a.val,(show A ≤ A ⊔ C from le_sup_left) a.property⟩,rfl⟩
  · intro a
    obtain ⟨b,rfl⟩ := (show Function.Surjective s.equiv from s.equiv.surjective) a
    erw [s.equiv.symm_apply_apply b]
    exact (s.vector_eq b).symm
  intro g a
  obtain ⟨b,rfl⟩ := (show Function.Surjective s.equiv from s.equiv.surjective) a
  refine ⟨s.equiv (α g b),?_,?_⟩
  · rw [s.equiv_apply,s.equiv_apply]; exact hc g b
  erw [s.equiv.symm_apply_apply b,s.equiv.symm_apply_apply (α g b)]
  exact (hα g b).symm
end
end Entropy
