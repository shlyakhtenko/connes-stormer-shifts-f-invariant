import Entropy.Matrix.MirrorSwaps
import Entropy.Matrix.BlockFlip

namespace Entropy
open Matrix VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {G H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J] [DecidableEq J]

theorem flip_conjugation (f g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hc : ∀ i j k l, Commute (siteUnit f i j) (siteUnit g k l)) (a : Matrix J J ℂ) :
    star (blockFlip f g) * f a * blockFlip f g = g a := by
  have e : blockFlip f g * f a = g a * blockFlip f g := by
    induction a using Matrix.induction_on' with
    | h_zero => simp
    | h_add a b h k => rw [map_add,map_add,mul_add,add_mul,h,k]
    | h_std_basis i k z =>
      rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
        map_smul,map_smul,mul_smul_comm,smul_mul_assoc]
      exact congrArg (z • ·) (blockFlip_intertwine f g hc i k)
  rw [blockFlip_star f g hc,e,mul_assoc,blockFlip_square f g hc,mul_one]

theorem matrix_mirror_swaps (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
    (N : VonNeumannAlgebra H) (X Y : I → H →L[ℂ] H) (supp : I → Finset G)
    (f : G → Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hf : ∀ x, representsFactor (W x) (f x))
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant)
    (hi : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ a b,
      ⟪Ω,(f x a * f y b) Ω⟫_ℂ = ⟪Ω,f x a Ω⟫_ℂ * ⟪Ω,f y b Ω⟫_ℂ)
    (hn : N ≤ (sitesJoin W V).commutant)
    (hl : ∀ j, ↑(supp j) ⊆ V → X j ∈ (sitesJoin W V).commutant)
    (he : ∀ j, ↑(supp j) ⊆ V → X j ∈ N.commutant)
    (hr : ∀ j, Y j ∈ sitesJoin W (supp j))
    (hm : ∀ j, ↑(supp j) ⊆ V → X j Ω = Y j Ω)
    (hu : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∃ j, ↑(supp j) ⊆ ({x,y} : Set G) ∧
      X j ∈ unitary (H →L[ℂ] H) ∧ Y j = blockFlip (f x) (f y)) :
    MirrorSwaps W Ω V N X Y supp := by
  refine ⟨hs,?_,hn,hl,he,hr,hm,?_⟩
  · intro x hx y hy hxy a ha b hb
    obtain ⟨u,rfl⟩ := (hf x a).mp ha
    obtain ⟨v,rfl⟩ := (hf y b).mp hb
    exact hi x hx y hy hxy u v
  intro x hx a ha y hy hxy
  obtain ⟨u,rfl⟩ := (hf x a).mp ha
  obtain ⟨j,hj,hx',hy'⟩ := hu x hx y hy hxy
  have hc (i k l m) : Commute (siteUnit (f x) i k) (siteUnit (f y) l m) :=
    mem_commutant_iff.mp (hs y x hxy.symm ((hf y _).mpr ⟨_,rfl⟩)) _ ((hf x _).mpr ⟨_,rfl⟩)
  refine ⟨j,hj,hx',?_⟩
  rw [hy',flip_conjugation _ _ hc]
  exact ⟨blockFlip_unitary _ _ hc,(hf y _).mpr ⟨u,rfl⟩⟩

end
end Entropy
