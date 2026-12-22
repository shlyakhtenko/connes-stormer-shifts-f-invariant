import Entropy.Matrix.CouplingGram
namespace Entropy
open VonNeumannAlgebra Finset
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000
attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (s : FaithfulNormalState M)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "π₀" => s.ρ.gnsStarAlgHom
local notation "N" => normalClosure (M := vnData M) π₀
local notation "Ω" => cyclicVector (M := vnData M) s.ρ
local notation "p" => modularPair s.model

variable (f : I → I → vnData M → ℂ)

omit [DecidableEq I] [Nonempty I] in
theorem joint_compression (hg : HasJointGram (A := vnData M) f)
    (hm : ∀ x, ∑ i, f i i x = s.ρ x) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (W : I → s.ρ.GNS →L[ℂ] K), ∀ i j x y,
        f j i (star x * y) = ⟪W i (π₀ x Ω), W j (π₀ y Ω)⟫_ℂ := by
  obtain ⟨K,g,u,c,w,hw⟩ := hg
  let e : (vnData M).carrier →ₗ[ℂ] s.ρ.GNS := {
    toFun x := π₀ x Ω
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun r x => by rw [map_smul]; rfl }
  have hn (x : vnData M) : ∑ i, ‖w i x‖ ^ 2 = ‖e x‖ ^ 2 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ),← hw,← map_sum,hm]
    exact congrArg Complex.re (cyclic_pair (M := vnData M) s.ρ x x).symm
  let W (i : I) := (w i).extendOfNorm e
  have he (i : I) (x : vnData M) : W i (π₀ x Ω) = w i x := by
    refine LinearMap.extendOfNorm_eq (f := w i) (e := e) (cyclic_dense (M := vnData M) s.ρ)
      ⟨1,?_⟩ x
    intro a
    rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← hn]
    exact single_le_sum (f := fun j => ‖w j a‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  refine ⟨K,g,u,c,W,?_⟩
  intro i j x y
  rw [he,he,hw]
end
end Entropy
