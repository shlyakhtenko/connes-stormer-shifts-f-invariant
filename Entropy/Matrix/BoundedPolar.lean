import Entropy.Matrix.TomitaSquare
import Entropy.Matrix.RealCommute

namespace Entropy
open ClosedSubmodule Complex
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

def tomitaAbsolute := CFC.sqrt (tomitaSquare S)

theorem absolute_square (x : H) :
    tomitaAbsolute S (tomitaAbsolute S x) = tomitaDifference S (tomitaDifference S x) :=
  DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self _ (tomita_square_nonneg S)) x

theorem absolute_commutes (x : H) :
    tomitaAbsolute S (tomitaDifference S x) = tomitaDifference S (tomitaAbsolute S x) :=
  real_commute_sqrt _ _ (tomita_square_nonneg S) (fun _ => rfl) x

theorem absolute_symmetric (x y : H) :
    ⟪tomitaAbsolute S x,y⟫_ℂ = ⟪x,tomitaAbsolute S y⟫_ℂ :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg _)).inner_left_eq_inner_right x y

theorem bounded_polar :
    ∃ J : H →ₗ⋆[ℂ] H, (∀ x, J (J x) = x) ∧
      (∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ) ∧
      (∀ x, J (tomitaAbsolute S x) = tomitaDifference S x) ∧
      ∀ x, J (tomitaDifference S x) = tomitaAbsolute S x := by
  let C := tomitaDifference S
  let A := tomitaAbsolute S
  let s := fun x y : H => (∃ v, x = C v ∧ y = A v) ∨ (∃ v, x = A v ∧ y = C v)
  have hd : Dense {x | ∃ y, s x y} := by
    refine Dense.mono ?_ (difference_dense S)
    rintro _ ⟨v,rfl⟩
    exact ⟨_,.inl ⟨v,rfl,rfl⟩⟩
  have hs (x y : H) (h : s x y) : s y x := by
    rcases h with ⟨v,rfl,rfl⟩ | ⟨v,rfl,rfl⟩
    · exact .inr ⟨v,rfl,rfl⟩
    exact .inl ⟨v,rfl,rfl⟩
  have he (x y : H) : ⟪A x,A y⟫_ℂ = ⟪C y,C x⟫_ℂ := by
    dsimp only [A,C]
    rw [← absolute_symmetric,absolute_square,difference_inner]
  have hm (x y : H) : ⟪C x,A y⟫_ℂ = ⟪C y,A x⟫_ℂ := by
    dsimp only [A,C]
    rw [← absolute_symmetric,absolute_commutes,difference_inner]
  have hi (x y z w : H) (h : s x y) (k : s z w) : ⟪y,w⟫_ℂ = ⟪z,x⟫_ℂ := by
    rcases h with ⟨u,rfl,rfl⟩ | ⟨u,rfl,rfl⟩ <;>
      rcases k with ⟨v,rfl,rfl⟩ | ⟨v,rfl,rfl⟩
    · exact he u v
    · apply (starRingEnd ℂ).injective
      rw [inner_conj_symm,inner_conj_symm]
      exact hm v u
    · exact hm u v
    exact (he v u).symm
  obtain ⟨J,hj,h₁,h₂⟩ := extend_conjugation s hd hs hi
  exact ⟨J,h₁,h₂,fun x => hj _ _ (.inr ⟨x,rfl,rfl⟩),fun x => hj _ _ (.inl ⟨x,rfl,rfl⟩)⟩

end
end Entropy
