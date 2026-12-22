import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Entropy
noncomputable section

theorem circle_retract {A : Type} [CommGroup A] (i : Circle →* A)
    (hi : Function.Injective i) : ∃ r : A →* Circle, ∀ z, r (i z) = z := by
  have hs : Function.Surjective Circle.expHom := by
    intro z
    exact ⟨Complex.arg (z.toMul : ℂ), congrArg Additive.ofMul (Circle.exp_arg z.toMul)⟩
  letI : DivisibleBy (Additive Circle) ℤ :=
    hs.divisibleBy _ (fun a n => map_zsmul Circle.expHom n a)
  let f : Additive Circle →ₗ[ℤ] Additive A := i.toAdditive.toIntLinearMap
  have hf : Function.Injective f := fun _ _ h => hi h
  obtain ⟨r,hr⟩ := (Module.Baer.of_divisible (Additive Circle)).injective.out f hf
    (LinearMap.id : Additive Circle →ₗ[ℤ] Additive Circle)
  exact ⟨r.toAddMonoidHom.toMultiplicative,fun z => hr (Additive.ofMul z)⟩

structure SymmetricPhase (G : Type) [CommGroup G] where
  a : G → G → Circle
  assoc : ∀ g h k, a g h*a (g*h) k = a h k*a g (h*k)
  symm : ∀ g h, a g h = a h g

variable {G : Type} [CommGroup G] (P : SymmetricPhase G)

theorem SymmetricPhase.unit_left (g : G) : P.a 1 g = P.a 1 1 := by
  have h := P.assoc 1 1 g
  simp only [one_mul] at h
  exact mul_right_cancel h.symm

namespace SymmetricPhase
@[ext] structure Extension (P : SymmetricPhase G) where
  base : G
  phase : Circle

noncomputable instance : CommGroup (Extension P) where
  mul x y := ⟨x.base*y.base,x.phase*y.phase*P.a x.base y.base⟩
  one := ⟨1,(P.a 1 1)⁻¹⟩
  inv x := ⟨x.base⁻¹,(P.a 1 1)⁻¹*(P.a x.base⁻¹ x.base)⁻¹*x.phase⁻¹⟩
  mul_assoc x y z := by
    apply Extension.ext
    · exact mul_assoc _ _ _
    · change x.phase*y.phase*P.a x.base y.base*z.phase*P.a (x.base*y.base) z.base =
        x.phase*(y.phase*z.phase*P.a y.base z.base)*P.a x.base (y.base*z.base)
      calc
        _ = x.phase*y.phase*z.phase*(P.a x.base y.base*P.a (x.base*y.base) z.base) := by ac_rfl
        _ = _ := by rw [P.assoc]; ac_rfl
  one_mul x := by
    apply Extension.ext
    · exact one_mul _
    · change (P.a 1 1)⁻¹*x.phase*P.a 1 x.base = x.phase
      rw [P.unit_left x.base,mul_comm _ x.phase,mul_assoc,inv_mul_cancel,mul_one]
  mul_one x := by
    apply Extension.ext
    · exact mul_one _
    · change x.phase*(P.a 1 1)⁻¹*P.a x.base 1 = x.phase
      rw [P.symm x.base,P.unit_left x.base,mul_assoc,inv_mul_cancel,mul_one]
  inv_mul_cancel x := by
    apply Extension.ext
    · exact inv_mul_cancel _
    · change (P.a 1 1)⁻¹*(P.a x.base⁻¹ x.base)⁻¹*x.phase⁻¹*x.phase*P.a x.base⁻¹ x.base =
        (P.a 1 1)⁻¹
      rw [mul_assoc _ x.phase⁻¹,inv_mul_cancel,mul_one,mul_assoc,inv_mul_cancel,mul_one]
  mul_comm x y := by
    apply Extension.ext
    · exact mul_comm _ _
    · change x.phase*y.phase*P.a x.base y.base = y.phase*x.phase*P.a y.base x.base
      rw [P.symm,mul_comm x.phase]

noncomputable def fiber : Circle →* Extension P where
  toFun z := ⟨1,z*(P.a 1 1)⁻¹⟩
  map_one' := Extension.ext rfl (one_mul _)
  map_mul' z w := by
    apply Extension.ext
    · exact (one_mul _).symm
    · change z*w*(P.a 1 1)⁻¹ = z*(P.a 1 1)⁻¹*(w*(P.a 1 1)⁻¹)*P.a 1 1
      rw [mul_assoc (z*_ ) (w*_ ),mul_assoc w,inv_mul_cancel,mul_one]
      ac_rfl

noncomputable def sectionAt (g : G) : Extension P := ⟨g,1⟩

end SymmetricPhase
open SymmetricPhase

theorem SymmetricPhase.split_phase : ∃ c : G → Circle, ∀ g h, c (g*h) = P.a g h*c g*c h := by
  obtain ⟨r,hr⟩ := circle_retract P.fiber (by
    intro z w h
    exact mul_right_cancel (congrArg Extension.phase h))
  refine ⟨fun g => (r (P.sectionAt g))⁻¹,fun g h => ?_⟩
  have e : P.sectionAt g*P.sectionAt h = P.fiber (P.a g h)*P.sectionAt (g*h) := by
    apply Extension.ext
    · exact (one_mul _).symm
    · change (1:Circle)*1*P.a g h = P.a g h*(P.a 1 1)⁻¹*1*P.a 1 (g*h)
      rw [P.unit_left (g*h),one_mul,one_mul,mul_one,mul_assoc,inv_mul_cancel,mul_one]
  have he := congrArg r e
  rw [map_mul,map_mul,hr] at he
  rw [mul_assoc,← mul_inv,he,mul_inv,← mul_assoc,mul_inv_cancel,one_mul]

end
end Entropy
