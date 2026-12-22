import Entropy.Matrix.Copied

namespace Entropy
open Finset
noncomputable section
variable {G K C : Type} [DecidableEq G] [DecidableEq K] [CommSemiring C]
  (P : G → K → C) {A B : Finset G}

def wordAtom (A : Finset G) (w : Config A K) := ∏ g : A, P g (w g)

omit [DecidableEq K] in
theorem wordAtom_sum [Fintype K] (h : ∀ g, ∑ i, P g i = 1) (A : Finset G) :
    ∑ w : Config A K, wordAtom P A w = 1 := by
  unfold wordAtom
  rw [← Fintype.prod_sum (fun g : A => P g)]
  simp [h]

variable (ho : ∀ g i j, P g i * P g j = if i = j then P g j else 0)

include ho in
theorem wordAtom_site (v : Config B K) (g : B) (i : K) :
    P g i * wordAtom P B v = if i = v g then wordAtom P B v else 0 := by
  unfold wordAtom
  rw [← mul_prod_erase univ (fun t : B => P t (v t)) (mem_univ g),← mul_assoc,ho]
  split <;> simp

def restrictWord (h : A ⊆ B) (v : Config B K) : Config A K :=
  fun g => v ⟨g,h g.property⟩

include ho in
theorem wordAtom_mul (h : A ⊆ B) (u : Config A K) (v : Config B K) :
    wordAtom P A u * wordAtom P B v =
      if u = restrictWord h v then wordAtom P B v else 0 := by
  have he (g : A) : P g (u g) * wordAtom P B v =
      if u g = restrictWord h v g then wordAtom P B v else 0 :=
    wordAtom_site P ho v ⟨g,h g.property⟩ (u g)
  unfold wordAtom at *
  split
  · next hu =>
      subst u
      generalize (univ : Finset A) = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert g s hg ih =>
        rw [prod_insert hg,mul_assoc,ih]
        simpa using he g
  · next hu =>
      obtain ⟨g,hg⟩ := Function.ne_iff.mp hu
      rw [← prod_erase_mul univ (fun t : A => P t (u t)) (mem_univ g),mul_assoc,he,
        if_neg hg,mul_zero]

end
end Entropy
