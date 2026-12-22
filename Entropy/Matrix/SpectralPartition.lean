import Entropy.Matrix.DiagonalClosure
import Entropy.Matrix.AbelianInvariant

namespace Entropy
open Matrix Finset
noncomputable section
variable {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  {T M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  (ρ : M →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  (S : TensorSystem (FreeGroup ι) T) (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (φ : Channel T M)

theorem spectral_partition (hi : Function.Injective ρ)
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (hf : ∀ A (i : Config A I),
      ρ (φ (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) =
        π (tensorWord (localUnits S.site S.commute (baseHom S b)) i i)) :
    ∃ Q : OrbitPartition α I, ∀ A i, ρ (orbitWord α Q A i) =
      π (tensorWord (localUnits S.site S.commute (baseHom S b)) i i) := by
  let s := localUnits S.site S.commute (baseHom S b)
  let x := fun i => φ (s.unit 1 i i)
  have h (g : FreeGroup ι) (i : I) : ρ (α g (x i)) = π (s.unit g i i) := by
    have hg : S.shift g (s.unit 1 i i) = s.unit g i i := by
      change S.shift g (S.site 1 _) = S.site g _
      rw [S.shifted,mul_one]
    unfold x
    rw [← he,hg]
    have ht : tensorWord s (A := {g}) (fun _ => i) (fun _ => i) = s.unit g i i := by
      simp [tensorWord,wordEntry]
    rw [← ht]
    exact hf _ _
  have hx (i : I) : ρ (x i) = π (s.unit 1 i i) := by simpa using h 1 i
  let P : LabelPartition I M := {
    atom := x
    total := by
      apply hi
      rw [map_sum,map_one]
      simp_rw [hx]
      change ∑ i, π (S.site 1 (b (single i i 1))) = 1
      rw [← map_sum,← map_sum,← map_sum,Matrix.sum_single_one,map_one,map_one,map_one]
    ortho := by
      intro i k
      apply hi
      rw [map_mul,hx,hx,← map_mul]
      change π (S.site 1 (b (single i i 1)) * S.site 1 (b (single k k 1))) = _
      rw [← map_mul,← map_mul]
      split
      · next he =>
        subst k
        rw [single_mul_single_same,one_mul,hx]
        rfl
      · next he =>
        rw [single_mul_single_of_ne (1 : ℂ) _ _ _ he,map_zero,map_zero,map_zero,map_zero]
    adj := by
      intro i
      apply hi
      rw [map_star,hx]
      change star (π (S.site 1 (b (single i i 1)))) = _
      rw [← map_star,← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one]
      rfl }
  have hcomm (g k : FreeGroup ι) (i t : I) : Commute (α g (x i)) (α k (x t)) := by
    apply hi
    rw [map_mul,map_mul,h,h]
    by_cases e : g = k
    · subst k
      rw [← map_mul,← map_mul,mapped_units,mapped_units]
      by_cases he : i = t
      · subst t; rfl
      · rw [if_neg he,if_neg (Ne.symm he)]
    · exact ((s.comm g k e i i t t).map π).eq
  let Q : OrbitPartition α I := ⟨P,hcomm⟩
  refine ⟨Q,?_⟩
  intro A i
  unfold orbitWord tensorWord
  rw [Finset.map_noncommProd,Finset.map_noncommProd]
  apply noncommProd_congr rfl
  intro g hg
  rw [wordEntry,wordEntry,dif_pos hg,dif_pos hg]
  exact h _ _

end
end Entropy
