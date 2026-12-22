import Entropy.Matrix.GNSImage

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)

structure FaithfulNormalState where
  ρ : (vnData M).carrier →ₚ[ℂ] ℂ
  unit : ρ 1 = 1
  faithful : ∀ a : (vnData M).carrier, ρ (star a * a) = 0 → a = 0
  normal : ∃ w : vectorSpacePredual M, ∀ a : M.toStarSubalgebra, ρ a = w.val a

def pullModular {A B : AlgebraData} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (m : ModularModel B K) (e : A ≃⋆ₐ[ℂ] B) : ModularModel A K where
  ξ := m.ξ
  norm := m.norm
  act := m.act.comp e.toAlgEquiv.toLinearEquiv.toLinearMap
  one x := by change m.act (e 1) x = x; rw [map_one,m.one]
  mul a b x := by
    change m.act (e (a*b)) x = m.act (e a) (m.act (e b) x)
    rw [map_mul,m.mul]
  adjoint a x y := by
    change ⟪x,m.act (e (star a)) y⟫_ℂ = ⟪m.act (e a) x,y⟫_ℂ
    rw [map_star,m.adjoint]
  J := m.J
  invol := m.invol
  anti := m.anti
  fixed := m.fixed
  commute a b x := m.commute (e a) (e b) x

variable {M} (s : FaithfulNormalState M)
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ

def FaithfulNormalState.equiv : (vnData M).carrier ≃⋆ₐ[ℂ] (N).toStarSubalgebra :=
  (gns_normal_equiv M s.ρ s.normal.choose s.normal.choose_spec s.faithful).choose

theorem FaithfulNormalState.equiv_apply (a : vnData M) : (s.equiv a).val = π₀ a :=
  (gns_normal_equiv M s.ρ s.normal.choose s.normal.choose_spec s.faithful).choose_spec a

theorem FaithfulNormalState.cyclic : DenseRange (fun a : (N).toStarSubalgebra => a.val Ω) := by
  refine Dense.mono ?_ (cyclic_dense (M := vnData M) s.ρ)
  rintro _ ⟨a,rfl⟩
  exact ⟨s.equiv a, DFunLike.congr_fun (s.equiv_apply a) Ω⟩

theorem FaithfulNormalState.separating : ∀ a ∈ N, a Ω = 0 → a = 0 := by
  intro a ha h
  obtain ⟨b,hb⟩ := s.equiv.surjective ⟨a,ha⟩
  have he : π₀ b = a := (s.equiv_apply b).symm.trans (congrArg Subtype.val hb)
  rw [← he] at h ⊢
  rw [gns_separating M s.ρ s.faithful b h,map_zero]

theorem FaithfulNormalState.vector_eq (a : vnData M) : vecForm Ω (s.equiv a).val = s.ρ a := by
  have h := cyclic_pair (M := vnData M) s.ρ 1 a
  rw [map_one,ContinuousLinearMap.one_apply,star_one,one_mul] at h
  rw [s.equiv_apply]
  exact h

theorem FaithfulNormalState.norm : ⟪Ω,Ω⟫_ℂ = 1 := by
  have h := s.vector_eq 1
  rw [map_one,s.unit] at h
  exact h

theorem FaithfulNormalState.nontrivial : Nontrivial s.ρ.GNS := by
  refine ⟨Ω,0,fun h => ?_⟩
  have he := s.norm
  rw [h,inner_zero_left] at he
  exact zero_ne_one he

def FaithfulNormalState.model : ModularModel (vnData M) s.ρ.GNS := by
  letI := s.nontrivial
  exact pullModular (polarModel N Ω s.cyclic s.separating s.norm) s.equiv

theorem FaithfulNormalState.model_vector : s.model.ξ = Ω := by
  letI := s.nontrivial
  exact (polar_model_spec N Ω s.cyclic s.separating s.norm).1

theorem FaithfulNormalState.model_act (a : vnData M) (x : s.ρ.GNS) : s.model.act a x = π₀ a x := by
  letI := s.nontrivial
  exact ((polar_model_spec N Ω s.cyclic s.separating s.norm).2.1 (s.equiv a) x).trans
    (DFunLike.congr_fun (s.equiv_apply a) x)

theorem FaithfulNormalState.model_J : s.model.J = polarJ (orbitStandard N Ω s.cyclic s.separating) := by
  letI := s.nontrivial
  exact (polar_model_spec N Ω s.cyclic s.separating s.norm).2.2

theorem FaithfulNormalState.model_normal (x y : s.ρ.GNS) :
    ∃ w : vectorSpacePredual M, ∀ a : vnData M, ⟪x,s.model.act a y⟫_ℂ = (concretePredual M).symm a w := by
  refine ⟨⟨_,gns_normal_coeff M s.ρ s.normal.choose s.normal.choose_spec x y⟩,fun a => ?_⟩
  rw [s.model_act]
  rfl

end
end Entropy
