import Entropy.Matrix.ImagResolvent
import Entropy.Matrix.SelfAdjointNet
import Entropy.Matrix.GNSBounded

namespace Entropy
open Complex Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]

theorem small_resolvent_lift (π : A →⋆ₐ[ℂ] B) (hi : Function.Injective π)
    {T : B} (hs : IsSelfAdjoint T) (ht : ‖T‖ < 1)
    {b : A} (hb : π b = imagRes T) : ∃ a : A, π a = T := by
  let i := algebraMap ℂ A I
  let j := algebraMap ℂ B I
  have hπ : π i = j := π.commutes I
  have he : (j-T) * π b = 1 := by rw [hb]; exact Ring.mul_inverse_cancel _ (imag_unit hs)
  have hn : ‖1-i*b‖ < 1 := by
    rw [← NonUnitalStarAlgHom.norm_map π hi, map_sub,map_one,map_mul,hπ,
      show (1 : B) - j * π b = -(T * π b) by rw [← he, sub_mul]; abel, norm_neg, hb]
    exact lt_of_le_of_lt ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (imag_norm hs))) ht
  have hu := isUnit_one_sub_of_norm_lt_one hn
  rw [sub_sub_cancel] at hu
  let c := Ring.inverse (i*b)
  have hc : (i*b) * c = 1 := Ring.mul_inverse_cancel _ hu
  have hm := congrArg π hc
  rw [map_mul,map_mul,hπ,map_one] at hm
  have hz : (j-T)*(j*π b) = j := by
    have hcom : Commute (j-T) j := (Algebra.commutes I (j-T)).symm
    rw [← mul_assoc,hcom.eq,mul_assoc,he,mul_one]
  refine ⟨i-i*c,?_⟩
  have hv : j * π c = j-T := by
    calc
      _ = (j-T)*(j*π b) * π c := congrArg (· * π c) hz.symm
      _ = _ := by rw [mul_assoc, hm, mul_one]
  rw [map_sub,map_mul,hπ,hv,sub_sub_cancel]

attribute [local instance] vpGroup vpSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ρ : (vnData M).carrier →ₚ[ℂ] ℂ)
  (w : vectorSpacePredual M) (hw : ∀ z : M.toStarSubalgebra, ρ z = w.val z)
local notation "π₀" => ρ.gnsStarAlgHom

include hw in
theorem gns_resolvent_lift (T : ρ.GNS →L[ℂ] ρ.GNS)
    (ht : T ∈ normalClosure (M := vnData M) π₀) (hs : IsSelfAdjoint T) :
    ∃ b : (vnData M).carrier, π₀ b = imagRes T := by
  classical
  obtain ⟨u,hu⟩ := sa_strong_net (M := vnData M) π₀ T ht hs
  let F := Ultrafilter.of (atTop : Filter (Finset ρ.GNS × ℕ))
  have h (j) : IsSelfAdjoint (π₀ (u j).val) := (u j).property.map π₀
  have he (x y : ρ.GNS) :
      Tendsto (fun j => ⟪x,π₀ (imagRes (u j).val) y⟫_ℂ) (F : Filter _)
        (𝓝 ⟪x,imagRes T y⟫_ℂ) := by
    have hh := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (imag_strong hs h hu y)
    exact (hh.mono_left (Ultrafilter.of_le _)).congr
      (fun j => by rw [imag_map _ (u j).property])
  obtain ⟨b,_,hb⟩ := gns_bounded_limit M ρ w hw F (fun j => imagRes (u j).val)
    (fun j => imag_norm (u j).property) (imagRes T) he
  exact ⟨b,hb⟩

end
end Entropy
