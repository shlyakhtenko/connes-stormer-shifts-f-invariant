import Entropy.Matrix.ModuleVariationalDiagonal
namespace Entropy
open VonNeumannAlgebra Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {F H ι : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq ι] [Fintype ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

abbrev ModuleStatistics (κ : Type) := (Finset (FreeGroup κ) → ℝ) × (Finset (FreeGroup κ) → ℝ) × ℝ

/-- The label entropy, conditional label entropy and dimension of a stationary
finite-alphabet coupling in its joint cyclic representation, subject to (A.4). -/
def moduleAdmissible (N : VonNeumannAlgebra F) (ξ : F) (V : G →* (F ≃ₗᵢ[ℂ] F))
    (p : ModuleStatistics ι) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (A C : VonNeumannAlgebra H) (Ω : H) (U : G →* (H ≃ₗᵢ[ℂ] H))
    (θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (K : Type) (_ : Fintype K) (_ : DecidableEq K) (P : OrbitPartition (moduleAction U) K)
    (τ : (H →L[ℂ] H) →ₗ[ℝ] ℝ),
    ‖Ω‖ = 1 ∧ DenseRange (fun a : (A ⊔ C).toStarSubalgebra => a.val Ω) ∧
    (∀ a, vecForm ξ (θ a).val = vecForm Ω a.val) ∧ (∀ g, U g Ω = Ω) ∧
    (∀ g (a : A.toStarSubalgebra), ∃ c : A.toStarSubalgebra,
      (U g).conjStarAlgEquiv a.val = c.val ∧ (V g).conjStarAlgEquiv (θ a).val = (θ c).val) ∧
    (sSup (range (fun k => partitionAlgebra (orbitBlock (moduleAction U) P k))) = C) ∧
    (∀ z ∈ A.commutant, τ ((vectorOrbit A Ω).starProjection * z) = (vecForm Ω z).re) ∧
    ModuleLabelTrace A.commutant C τ (vectorOrbit A Ω).starProjection p.2.2 U ∧
    p.1 = (fun k => spectralSum (branchMass (orbitBlock (moduleAction U) P k) Ω)) ∧
    ∀ k, HasLabelEntropy A Ω (orbitBlock (moduleAction U) P k) (p.2.1 k)

theorem module_factor_transport (A : VonNeumannAlgebra H) (N : VonNeumannAlgebra F)
    (θ : A.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (hf : ∀ a ∈ N, a ∈ N.commutant → ∃ c : ℂ, a = c • (1 : F →L[ℂ] F))
    (x : H →L[ℂ] H) (hx : x ∈ A) (hy : x ∈ A.commutant) :
    ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) := by
  let a : A.toStarSubalgebra := ⟨x,hx⟩
  have h : (θ a).val ∈ N.commutant := by
    apply mem_commutant_iff.mpr
    intro y hY
    obtain ⟨b,hb⟩ := (show Function.Surjective θ from θ.surjective) ⟨y,hY⟩
    have he : b*a = a*b := Subtype.ext (mem_commutant_iff.mp hy _ b.property)
    have e := congrArg θ he
    rw [map_mul,map_mul,hb] at e
    exact congrArg Subtype.val e
  obtain ⟨c,hc⟩ := hf _ (θ a).property h
  have he : θ a = θ (c • (1 : A.toStarSubalgebra)) := by
    rw [map_smul,map_one]
    exact Subtype.ext hc
  exact ⟨c,congrArg Subtype.val (θ.injective he)⟩

theorem module_class_upper {T : AlgebraData} [Nontrivial T]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (hr : 1 ≤ Fintype.card ι) (S : TensorSystem G T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)
    (π : T →⋆ₐ[ℂ] (F →L[ℂ] F)) (ξ : F) (σ : Density I)
    (hs : eigenSpanState (normalClosure π) ξ)
    (hp : ∀ A (i k : Config A I),
      vecForm ξ (π (tensorWord (localUnits S.site S.commute (baseHom S b)) k i)) =
        powerEntry σ i k)
    (V : G →* (F ≃ₗᵢ[ℂ] F)) (hv : ∀ g, V g ξ = ξ)
    (hw : ∀ g a z, π (S.shift g a) (V g z) = V g (π a z))
    (hf : ∀ a ∈ stateCentralizer (normalClosure π) ξ,
      a ∈ (stateCentralizer (normalClosure π) ξ).commutant → ∃ c : ℂ, a = c • (1 : F →L[ℂ] F))
    (p : ModuleStatistics ι) (had : moduleAdmissible (stateCentralizer (normalClosure π) ξ) ξ V p) :
    f p.2.1 = (((1 - (Fintype.card ι : ℝ))*Real.log p.2.2 : ℝ) : EReal) ∧
    f p.1 - f p.2.1 ≤ (vonEntropy σ : EReal) := by
  obtain ⟨E,_,_,_,A,C,Ω,U,θ,K,_,_,P,τ,hΩ,_,hθ,hu,ha,hc,hn,m,he,hd⟩ := had
  have htr (x) (hx : x ∈ A) (y) (hy : y ∈ A) : vecForm Ω (x*y) = vecForm Ω (y*x) := by
    let a : A.toStarSubalgebra := ⟨x,hx⟩
    let c : A.toStarSubalgebra := ⟨y,hy⟩
    change vecForm Ω (a*c).val = vecForm Ω (c*a).val
    rw [← hθ,← hθ,map_mul,map_mul]
    exact ((stateCentralizer_iff _ _ _).mp (θ a).property).2 _
      ((stateCentralizer_iff _ _ _).mp (θ c).property).1
  have hm : Monotone (fun k => partitionAlgebra (orbitBlock (moduleAction U) P k)) :=
    left_refines (M := operatorData E) (StarAlgHom.id ℂ (E →L[ℂ] E)) (moduleAction U) P
  obtain ⟨d,_,hd',_,hf'⟩ := module_dimension_araki A Ω hr _ C hm hc τ _ U htr hn m
  have hact (g) (a : A.toStarSubalgebra) : ∃ c : A.toStarSubalgebra,
      U g (a.val Ω) = c.val Ω ∧ V g ((θ a).val ξ) = (θ c).val ξ := by
    obtain ⟨c,h₁,h₂⟩ := ha g a
    refine ⟨c,?_,?_⟩
    · rw [← h₁,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        show (U g).symm Ω = Ω from (U g).symm_apply_eq.mpr (hu g).symm]
    rw [← h₂,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show (V g).symm ξ = ξ from (V g).symm_apply_eq.mpr (hv g).symm]
  obtain ⟨e,he',_,hb⟩ := module_coupling_upper hr S b π ξ σ hs hp V hv hw A Ω hΩ θ hθ U hact
    (moduleAction U) (module_action_fixed U Ω hu) P C hc (module_factor_transport A _ θ hf) τ _ hn m
  rw [he,hd' _ hd]
  rw [hd' _ he'] at hb
  exact ⟨hf',hb⟩
end
end Entropy
