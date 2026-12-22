import Entropy.Matrix.MirrorTail
import Entropy.Matrix.ChartMarginal

namespace Entropy
open VonNeumannAlgebra Filter Topology MulOpposite Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] (W : G → VonNeumannAlgebra H)
  (M : VonNeumannAlgebra H) (Ω : H)

def matchedPairs := {p : (H →L[ℂ] H) × (H →L[ℂ] H) // p.1 ∈ M ∧ p.1 Ω = p.2 Ω}

def tailPairs (K : Finset G) : Set (matchedPairs M Ω) :=
  {p | p.val.2 ∈ sitesJoin W (↑K : Set G)ᶜ}

theorem tail_witness
    (hm : M ≤ (sitesJoin W Set.univ).commutant)
    (hc : ∀ i j, i ≠ j → W i ≤ (W j).commutant)
    (hd : DenseRange (fun a : ((M ⊔ sitesJoin W Set.univ).commutant ⊔
      sitesJoin W Set.univ).toStarSubalgebra => a.val Ω))
    (x : H) (hx : x ≠ 0) :
    ∃ (K : Finset G) (w : H), ⟪x,w⟫_ℂ ≠ 0 ∧
      ∀ a ∈ M, ∀ b ∈ sitesJoin W (↑K : Set G)ᶜ, a Ω = b Ω → a w = b w := by
  let L := fun p : matchedPairs M Ω => p.val.1
  let D := fun p : matchedPairs M Ω => p.val.2
  have ha : Antitone (tailPairs W M Ω) :=
    fun _ _ h _ hp => sitesJoin_mono W (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h)) hp
  have ht := mirror_tail_limit L D W M Ω hm hc hd (tailPairs W M Ω) ha
    (fun p => p.property.1) (fun _ _ h => h) (fun p => p.property.2) x
  obtain ⟨K,hK⟩ := (ht.eventually (isOpen_ne.mem_nhds hx)).exists
  let E := mirrorSpace L D (tailPairs W M Ω K)
  let w := E.starProjection x
  have hw : w ∈ E := Submodule.starProjection_apply_mem _ _
  refine ⟨K,w,?_,fun a ha b hb he => hw ⟨(a,b),ha,he⟩ hb⟩
  have h : ⟪x-w,w⟫_ℂ = 0 := Submodule.starProjection_inner_eq_zero _ _ hw
  rw [inner_sub_left,sub_eq_zero] at h
  rw [h]
  exact inner_self_ne_zero.mpr hK

end
end Entropy
