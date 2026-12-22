import Entropy.Matrix.ModuleVariationalConjugation
import Entropy.Matrix.ModuleVariationalStandard
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
variable {H ι I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq ι] [Fintype ι] [Fintype I] [DecidableEq I] {M : AlgebraData}
local notation "G" => FreeGroup ι

theorem module_standard_diagonal (A : VonNeumannAlgebra H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hd : DenseRange (fun a : A.toStarSubalgebra => a.val Ω))
    (ht : ∀ x ∈ A, ∀ y ∈ A, vecForm Ω (x*y) = vecForm Ω (y*x))
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (hu : ∀ g, U g Ω = Ω)
    (herg : ∀ x ∈ A, (∀ g, (U g).conjStarAlgEquiv x = x) →
      ∃ c : ℂ, x = c • (1 : H →L[ℂ] H))
    (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (hr : ∀ a, ρ a ∈ A) (hi : Function.Injective ρ)
    (ho : ∀ x ∈ A, ∃ a, ρ a = x)
    (α : G →* (M ≃⋆ₐ[ℂ] M)) (hc : ∀ g a, (U g).conjStarAlgEquiv (ρ a) = ρ (α g a))
    (P : OrbitPartition α I) (hg : generatesMASA α (fun a => vecForm Ω (ρ a)) P) :
    ∃ Q : OrbitPartition (moduleAction U) I,
      let C := sSup (range (fun k => partitionAlgebra (orbitBlock (moduleAction U) Q k)))
      ModuleLabelTrace A.commutant C (moduleVectorTrace Ω) (vectorOrbit A Ω).starProjection 1 U ∧
      f (fun k => spectralSum (branchMass (orbitBlock (moduleAction U) Q k) Ω)) =
        orbitRate α (fun a => vecForm Ω (ρ a)) P := by
  have h := trace_eigen_span A Ω (vecForm_one Ω hΩ) hd ht
  obtain ⟨m,rfl,ha,hs⟩ := (eigen_state_model_iff A Ω).mp h
  have hn (g) (x) (hx : x ∈ A) : (U g).conjStarAlgEquiv x ∈ A := by
    obtain ⟨a,rfl⟩ := ho x hx
    rw [hc]
    exact hr _
  have hm := module_mirror_covariant U m ha hs ht hu hn
  have he (g a) : moduleAction U g (moduleMirror m ρ a) = moduleMirror m ρ (α g a) := by
    change (U g).conjStarAlgEquiv (mirror m (ρ a)) = mirror m (ρ (α g a))
    rw [hm,hc]
  obtain ⟨Q,hq⟩ := module_mirror_word m ρ α P (moduleAction U) he
  refine ⟨Q,?_⟩
  intro C
  have hcent : stateCentralizer A m.ξ = A := by
    apply le_antisymm
    · exact fun x hx => ((stateCentralizer_iff _ _ x).mp hx).1
    exact fun x hx => (stateCentralizer_iff _ _ _).mpr ⟨hx,ht _ hx⟩
  have hr' : ∀ a, ρ a ∈ stateCentralizer A m.ξ := by rw [hcent]; exact hr
  have ho' : ∀ x ∈ stateCentralizer A m.ξ, ∃ a, ρ a = x := by rw [hcent]; exact ho
  have hx (x) (hx : x ∈ A.commutant) := (eigen_mirror_iff m ha hs x).mpr hx
  have hmas : C = (C ⊔ A).commutant :=
    orbit_complement ρ α P m ha hr' hi ho' hg hd (module_eigen_test A m.ξ h) hx
      (orbitBlock (moduleAction U) Q) hq
  refine ⟨module_standard_trace A m.ξ hΩ hd ht U hu C hmas
    (module_orbit_stability (moduleAction U) Q C rfl) ?_,?_⟩
  · intro x hxc hfixed
    have hx' : x ∈ A.commutant := vn_commute_mono le_sup_right (hmas.le hxc)
    obtain ⟨c,hc'⟩ := herg _ (hx x hx') (fun g => by rw [hm,hfixed])
    refine ⟨star c,?_⟩
    rw [← mirror_invol m x,hc']
    ext z
    simp [mirror_apply,m.invol]
  unfold orbitRate
  apply congrArg f
  funext B
  apply congrArg spectralSum
  funext i
  let x := ρ (orbitWord α P B i)
  have xs : star x = x := by unfold x; rw [← map_star,orbit_adj]
  have xp : x*x = x := by unfold x; rw [← map_mul,orbit_ortho,if_pos rfl]
  change ‖projectionAtom (orbitBlock (moduleAction U) Q B) i m.ξ‖^2 = (vecForm m.ξ x).re
  rw [hq,mirror_apply,m.fixed,module_tracial_flip m ha hs ht _ (hr _),projection_weight m.ξ xs xp]
  exact congrArg (fun a : H →L[ℂ] H => ‖a m.ξ‖^2) xs
end
end Entropy
