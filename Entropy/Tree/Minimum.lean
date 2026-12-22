import Entropy.Tree.Peak

namespace Entropy
open FreeGroup Finset
noncomputable section
abbrev FBasis (ι : Type*) := FreeGroup ι ≃* FreeGroup ι
variable {ι : Type*} [DecidableEq ι]

def flipHom (i : ι) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift (fun j => if j = i then (of j)⁻¹ else of j)

theorem flip_twice (i : ι) (x : FreeGroup ι) : flipHom i (flipHom i x) = x := by
  have h : ∀ j, ((flipHom i).comp (flipHom i)) (of j) = of j := by
    intro j
    by_cases e : j = i <;> simp [flipHom,e]
  exact (FreeGroup.lift_unique _ h).trans (FreeGroup.lift_of_apply x)

def flipGen (i : ι) : FBasis ι where
  toFun := flipHom i
  invFun := flipHom i
  left_inv := flip_twice i
  right_inv := flip_twice i
  map_mul' := (flipHom i).map_mul

theorem flip_path (b : FBasis ι) (i : ι) : BasisPath b ((flipGen i).trans b) := by
  apply BasisPath.turn i
  funext j
  ext x
  by_cases h : j = i <;> simp [basisShift, flipGen, flipHom, turned, h]

def Signed (b : FBasis ι) (p : FreeGroup ι) : Prop :=
  ∃ i, b (of i) = p ∨ b (of i) = p⁻¹

omit [DecidableEq ι] in
theorem signed_inv {b : FBasis ι} {p : FreeGroup ι} (h : Signed b p) : Signed b p⁻¹ := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by rw [inv_inv]; exact hi.symm⟩

variable [Fintype ι] [LinearOrder (ι × Bool)]

def cost (f : FreeGroup ι → ℕ) (b : FBasis ι) := ∑ i, f (b (of i))

def Best (b : FBasis ι) : Prop :=
  ∀ c, BasisPath b c → cost FreeGroup.norm b ≤ cost FreeGroup.norm c ∧
    (cost FreeGroup.norm b = cost FreeGroup.norm c → cost tie b ≤ cost tie c)

theorem minimum_exists (b : FBasis ι) : ∃ c, BasisPath b c ∧ Best c := by
  classical
  have h : ∃ n, ∃ c, BasisPath b c ∧ cost FreeGroup.norm c = n :=
    ⟨_,b,.refl _,rfl⟩
  obtain ⟨c,hc,ec⟩ := Nat.find_spec h
  have k : ∃ n, ∃ d, BasisPath b d ∧ cost FreeGroup.norm d = Nat.find h ∧ cost tie d = n :=
    ⟨_,c,hc,ec,rfl⟩
  obtain ⟨d,hd,ed,td⟩ := Nat.find_spec k
  refine ⟨d,hd,fun z hz => ?_⟩
  rw [ed,td]
  exact ⟨Nat.find_min' h ⟨z,.trans hd hz,rfl⟩,
    fun e => Nat.find_min' k ⟨z,.trans hd hz,e.symm,rfl⟩⟩

omit [LinearOrder (ι × Bool)] in
theorem flip_cost (b : FBasis ι) (i : ι) {f : FreeGroup ι → ℕ} (h : ∀ p, f p⁻¹ = f p) :
    cost f ((flipGen i).trans b) = cost f b := by
  apply sum_congr rfl
  intro j _
  by_cases e : j = i <;> simp [flipGen, flipHom, e, h]

theorem orient {b : FBasis ι} (hb : Best b) {p : FreeGroup ι} {i : ι}
    (hi : b (of i) = p ∨ b (of i) = p⁻¹) :
    ∃ c, Best c ∧ c (of i) = p ∧ ∀ j, j ≠ i → c (of j) = b (of j) := by
  rcases hi with h | h
  · exact ⟨b,hb,h,fun _ _ => rfl⟩
  refine ⟨(flipGen i).trans b,?_,by simp [flipGen,flipHom,h],?_⟩
  · intro c hc
    rw [flip_cost b i (f := FreeGroup.norm) (fun _ => norm_inv_eq),flip_cost b i tie_inv]
    exact hb c (.trans (flip_path b i) hc)
  · intro j hj
    simp [flipGen,flipHom,hj]

omit [LinearOrder (ι × Bool)] in
theorem move_cost (b : FBasis ι) {i j : ι} (ne : i ≠ j) (f : FreeGroup ι → ℕ) :
    cost f ((transvection ne).trans b) + f (b (of i)) =
      cost f b + f (b (of i) * b (of j)) := by
  let c := (transvection ne).trans b
  have he : ∑ k ∈ univ.erase i, f (c (of k)) = ∑ k ∈ univ.erase i, f (b (of k)) := by
    apply sum_congr rfl
    intro k hk
    simp [c, transvection, rightMove, (mem_erase.mp hk).1]
  have hi : c (of i) = b (of i) * b (of j) := by simp [c,transvection,rightMove]
  change cost f c + _ = _
  unfold cost
  rw [← add_sum_erase _ (fun k => f (c (of k))) (mem_univ i),
    ← add_sum_erase _ (fun k => f (b (of k))) (mem_univ i),he,hi]
  omega

theorem stable_move {b : FBasis ι} (hb : Best b) {i j : ι} (ne : i ≠ j) :
    ¬preferred (b (of i) * b (of j)) (b (of i)) := by
  have h := hb _ (.move b ne)
  have hn := move_cost b ne FreeGroup.norm
  have ht := move_cost b ne tie
  unfold preferred
  omega

theorem stable_signed {b : FBasis ι} (hb : Best b) {p q : FreeGroup ι}
    (hp : Signed b p) (hq : Signed b q) (ne : p ≠ q) (ni : p ≠ q⁻¹) :
    ¬preferred (p⁻¹ * q) p := by
  obtain ⟨i,hi⟩ := signed_inv hp
  obtain ⟨j,hj⟩ := hq
  rw [inv_inv] at hi
  have hij : i ≠ j := by
    rintro rfl
    rcases hi with h | h <;> rcases hj with k | k <;> rw [h] at k
    · exact ni (inv_eq_iff_eq_inv.mp k)
    · exact ne (inv_injective k)
    · exact ne k
    · exact ni k
  obtain ⟨c,hc,ec,fc⟩ := orient hb (p := p⁻¹) (by rw [inv_inv]; exact hi :
    b (of i) = p⁻¹ ∨ b (of i) = (p⁻¹)⁻¹)
  rw [← fc j (Ne.symm hij)] at hj
  obtain ⟨d,hd,ed,fd⟩ := orient hc hj
  have h := stable_move hd hij
  rw [fd i hij,ec,ed] at h
  simpa only [preferred,norm_inv_eq,tie_inv] using h

theorem unique_descent {b : FBasis ι} (hb : Best b) {p q y : FreeGroup ι}
    (sp : Signed b p) (sq : Signed b q)
    (hp : earlier (p⁻¹ * y) y) (hq : earlier (q⁻¹ * y) y) : p = q := by
  apply peak_unique hp hq
  intro u v h ne ni
  have hs : Signed b u ∧ Signed b v := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨sp,sq⟩
    · exact ⟨sq,sp⟩
  refine ⟨?_,stable_signed hb hs.1 hs.2 ne ni⟩
  have h' := stable_signed hb hs.2 hs.1 (Ne.symm ne) (fun e => ni (inv_eq_iff_eq_inv.mp e.symm))
  have e : v⁻¹ * u = (u⁻¹ * v)⁻¹ := by rw [mul_inv_rev,inv_inv]
  rw [e] at h'
  simpa only [preferred,norm_inv_eq,tie_inv] using h'

end
end Entropy
