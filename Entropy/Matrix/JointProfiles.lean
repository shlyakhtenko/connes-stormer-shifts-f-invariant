import Entropy.Matrix.StationaryJoint
import Entropy.Matrix.JointValues
import Entropy.Matrix.LineSuprema
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
local notation "Γ" => FreeGroup Unit
local notation "D" => Finset Γ
variable (α : Γ →* (vnData M ≃⋆ₐ[ℂ] vnData M))
  (hp : ∀ g a, s.ρ (α g a) = s.ρ a)
  {J : D → Type} [∀ B, Fintype (J B)] [∀ B, DecidableEq (J B)] [∀ B, Nonempty (J B)]
  (q : ∀ A, J A → J A → vnData M → ℂ)
open Matrix
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ
local notation "p" => modularPair s.model

open Filter Topology

def jointProfile :=
  ((fun A => jointMarginalValue (A := vnData M) (q A)),
   (fun A => sInf (jointTestValues (A := vnData M) (q A))))

def couplingProfiles : Set ((D → ℝ) × (D → ℝ)) :=
  {z | ∃ (F : D → Type) (_ : ∀ A, Fintype (F A)) (_ : ∀ A, DecidableEq (F A))
      (_ : ∀ A, Nonempty (F A)) (_ : Subsingleton (F ∅))
      (r : ∀ A, F A → F A → vnData M → ℂ),
    Nonempty (StationaryJoint s α r) ∧ z = jointProfile r}

def profileScores (Z : Set ((D → ℝ) × (D → ℝ))) : Set ℝ :=
  {r | ∃ z ∈ Z, r = (f z.1).toReal - z.2 {1}}

def profileRates (Z : Set ((D → ℝ) × (D → ℝ))) : Set ℝ :=
  {r | ∃ z ∈ Z, Tendsto (fun n : ℕ => (z.1 (lineBlock n) - z.2 (lineBlock n)) / n)
    atTop (𝓝 r)}

theorem channel_profile (v : ChannelFamily (vnData M) J) :
    jointProfile (fun A => jointEntries s (v.ch A)) = (lineEntropy p v,lineTests p v) := by
  simp only [jointProfile,joint_marginal_value,joint_test_values]
  rfl

include hp in
theorem coupling_profiles (z : (D → ℝ) × (D → ℝ)) :
    z ∈ couplingProfiles s α ↔
    ∃ (F : D → Type) (_ : ∀ A, Fintype (F A)) (_ : ∀ A, DecidableEq (F A))
      (_ : ∀ A, Nonempty (F A)) (_ : Subsingleton (F ∅)) (v : ChannelFamily (vnData M) F),
    (∀ g, Translates v (Equiv.mulLeft g) (α g)) ∧ z = (lineEntropy p v,lineTests p v) := by
  constructor
  · rintro ⟨F,a,b,c,d,r,h,rfl⟩
    obtain ⟨v,hv,he⟩ := (stationary_joint_iff s α hp r).mp h
    refine ⟨F,a,b,c,d,v,hv,?_⟩
    rw [← funext he,channel_profile]
  rintro ⟨F,a,b,c,d,v,hv,rfl⟩
  exact ⟨F,a,b,c,d,fun A => jointEntries s (v.ch A),
    (stationary_joint_iff s α hp _).mpr ⟨v,hv,fun _ => rfl⟩,(channel_profile s v).symm⟩

include hp in
theorem coupling_score_set : profileScores (couplingProfiles s α) = lineScores p α := by
  ext x
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨F,a,b,c,d,v,hv,rfl⟩ := (coupling_profiles s α hp z).mp hz
    exact ⟨F,a,b,c,d,v,hv,h⟩
  rintro ⟨F,a,b,c,d,v,hv,h⟩
  exact ⟨_,(coupling_profiles s α hp _).mpr ⟨F,a,b,c,d,v,hv,rfl⟩,h⟩

include hp in
theorem coupling_rate_set : profileRates (couplingProfiles s α) = stationaryLineRates s α := by
  ext x
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨F,a,b,c,d,v,hv,rfl⟩ := (coupling_profiles s α hp z).mp hz
    exact ⟨F,a,b,c,d,v,hv,h⟩
  rintro ⟨F,a,b,c,d,v,hv,h⟩
  exact ⟨_,(coupling_profiles s α hp _).mpr ⟨F,a,b,c,d,v,hv,rfl⟩,h⟩
end
end Entropy
