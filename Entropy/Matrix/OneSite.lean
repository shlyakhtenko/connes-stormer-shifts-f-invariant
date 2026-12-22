import Entropy.Matrix.HilbertSchmidt
import Entropy.Matrix.SumCoordinates

namespace Entropy
open Matrix
open scoped ComplexConjugate
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] (r : I → K) (a : I → ℂ)
  (hd : (diagonal a)ᴴ = diagonal a) (hn : ((diagonal a)ᴴ * diagonal a).trace = 1)

omit [Fintype K] [DecidableEq K] [Nonempty I] in
theorem hs_units (i j k l : I) :
    (modularPair (hsModel (diagonal a) hd hn)).form (single k i 1) (single j l 1) =
      if i = j ∧ k = l then a i * conj (a k) else 0 := by
  rw [hs_pairing,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_single,
    Matrix.mul_diagonal,diagonal_conjTranspose,Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    by_cases e : k = l
    · subst l
      simp [mul_comm]
    · simp [e]
  · simp [h]

theorem hs_density (u : Channel (fullMatrix I) (fullMatrix I)) (hu : ∀ x, u x = pinch r x) :
    (jointDensity (modularPair (hsModel (diagonal a) hd hn)) u u).matrix =
      matchColumns r a * (matchColumns r a)ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (modularPair (hsModel (diagonal a) hd hn)).form (u (single k i 1)) (u (single j l 1)) = _
  rw [match_entry,hu,hu,pinch_single,pinch_single]
  by_cases h : r k = r i
  · rw [if_pos h]
    by_cases e : r j = r l
    · rw [if_pos e,hs_units]
      simp [h]
    · rw [if_neg e,map_zero,if_neg (by rintro ⟨rfl,rfl,h'⟩; exact e h')]
  · rw [if_neg h,map_zero,LinearMap.zero_apply]
    simp [Ne.symm h]

theorem hs_entropies (u : Channel (fullMatrix I) (fullMatrix I)) (hu : ∀ x, u x = pinch r x) :
    let p := modularPair (hsModel (diagonal a) hd hn)
    vonEntropy (jointDensity p u u) = spectralSum (blockWeights r a) ∧
      matrixSiteEntropy p u = spectralSum (fun i => Complex.normSq (a i)) := by
  intro p
  have he := hs_density r a hd hn u hu
  exact ⟨match_entropy r a _ he,entropy_of_charpoly _ _
    (congrArg charpoly (match_marginal r a _ he))⟩

variable [Nonempty K] (d : K → Type)
  [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)]
local instance sumNonemptySite : Nonempty (Σ k, d k) :=
  ⟨⟨Classical.arbitrary K,Classical.arbitrary _⟩⟩

def sitePinching : Channel (fullMatrix (Σ k, d k)) (fullMatrix (Σ k, d k)) :=
  (sumRetract d).embed.comp (sumRetract d).project

theorem summand_entropy (b : (Σ k, d k) → ℂ)
    (hstar : (diagonal b)ᴴ = diagonal b) (htrace : ((diagonal b)ᴴ * diagonal b).trace = 1) :
    let p := modularPair (hsModel (diagonal b) hstar htrace)
    let v := sitePinching d
    vonEntropy (jointDensity p v v) =
      spectralSum (fun k => ∑ i : d k, Complex.normSq (b ⟨k,i⟩)) ∧
      matrixSiteEntropy p v = spectralSum (fun i => Complex.normSq (b i)) := by
  have e : blockWeights Sigma.fst b = fun k => ∑ i : d k, Complex.normSq (b ⟨k,i⟩) := by
    funext k
    rw [blockWeights,Fintype.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have h := hs_entropies Sigma.fst b hstar htrace (sitePinching d) (sum_pinch d)
  rwa [e] at h

theorem full_site_pure :
    vonEntropy (jointDensity (modularPair (hsModel (diagonal a) hd hn))
      (matrixIdentity I) (matrixIdentity I)) = 0 := by
  let r := fun _ : I => ()
  have hp : ∀ x, matrixIdentity I x = pinch r x := by
    intro x
    change x = pinch r x
    ext i j
    simp [pinch_entry,r]
  have h := (hs_entropies r a hd hn (matrixIdentity I) hp).1
  have hw : blockWeights r a () = 1 := by
    apply Complex.ofReal_injective
    simpa [blockWeights,r,diagonal_conjTranspose,diagonal_mul_diagonal,trace,
      Complex.mul_conj,mul_comm] using hn
  rw [h]
  simp [spectralSum,hw]

end
end Entropy
