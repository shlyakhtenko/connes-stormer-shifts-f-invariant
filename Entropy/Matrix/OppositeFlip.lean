import Entropy.Matrix.BlockFlip

namespace Entropy
open VonNeumannAlgebra
noncomputable section
set_option maxHeartbeats 850000
variable {K L J : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] [Fintype J] [DecidableEq J]

theorem opposite_flip (D : VonNeumannAlgebra K) (ψ : D.toStarSubalgebra →+ (L →L[ℂ] L))
    (hm : ∀ a b, ψ (a*b) = ψ b * ψ a)
    (d e : Matrix J J ℂ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (f g : Matrix J J ℂ →⋆ₐ[ℂ] (L →L[ℂ] L))
    (hd : ∀ i k, siteUnit d i k ∈ D) (he : ∀ i k, siteUnit e i k ∈ D)
    (hf : ∀ i k, ψ ⟨_,hd i k⟩ = siteUnit f k i)
    (hg : ∀ i k, ψ ⟨_,he i k⟩ = siteUnit g k i)
    (hc : ∀ i j k l, Commute (siteUnit f i j) (siteUnit g k l))
    (a : D.toStarSubalgebra) (ha : a.val = blockFlip d e) : ψ a = blockFlip f g := by
  have h : a = ∑ i, ∑ k, (⟨_,hd i k⟩ : D.toStarSubalgebra) * ⟨_,he k i⟩ := by
    apply Subtype.ext
    rw [ha]
    change _ = D.toStarSubalgebra.subtype _
    simp [map_sum,blockFlip]
  rw [h,Finset.sum_comm]
  unfold blockFlip
  simp only [map_sum,hm,hf,hg]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => (hc i k k i).eq.symm

end
end Entropy
