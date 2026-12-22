import Entropy.Tree.TwoCopies

/-! Connected inclusions with an arbitrary common root, for the left Cayley graph. -/
namespace Entropy
open Finset FreeGroup
noncomputable section
variable {ι : Type*} [DecidableEq ι]
local notation "G" => FreeGroup ι

def translate (r : G) (A : Finset G) := A.map (Equiv.mulRight r).toEmbedding

omit [DecidableEq ι] in
theorem mem_translate (x r : G) (A : Finset G) :
    x ∈ translate r A ↔ x * r⁻¹ ∈ A := mem_map_equiv

omit [DecidableEq ι] in
theorem untranslate (r : G) (A : Finset G) : translate r (translate r⁻¹ A) = A := by
  ext x
  simp [mem_translate]

theorem translate_expand (i : ι) (r : G) (A : Finset G) :
    expand shift i (translate r A) = translate r (expand shift i A) := by
  ext x
  simp only [mem_translate, expand, mem_union, mem_map_equiv]
  change _ ∨ (of i)⁻¹ * x * r⁻¹ ∈ A ↔ _ ∨ (of i)⁻¹ * (x * r⁻¹) ∈ A
  rw [mul_assoc]

/-- From each vertex r, paths in A become paths from 1 after multiplying on the right by r⁻¹. -/
def CayleyConnected (A : Finset G) : Prop :=
  A.Nonempty ∧ ∀ r ∈ A, Rooted (translate r⁻¹ A)

variable [Fintype ι] {A B : Finset (FreeGroup ι)}

theorem translated_size (r : G) (A : Finset G) :
    F shift size (translate r A) = F shift size A := by
  simp only [F, translate_expand, size]
  simp [translate]

theorem connected_chain (g : Finset G → ℝ)
    (step : ∀ U x, x ∉ U → F shift size (insert x U) = F shift size U →
      g (insert x U) ≤ g U)
    (ha : CayleyConnected A) (hb : CayleyConnected B) (hab : A ⊆ B) : g B ≤ g A := by
  obtain ⟨r,hr⟩ := ha.1
  have sub : translate r⁻¹ A ⊆ translate r⁻¹ B := Finset.map_subset_map.mpr hab
  have h := rooted_chain (fun U => g (translate r U)) (B := translate r⁻¹ B)
  suffices hh : g (translate r (translate r⁻¹ B)) ≤ g (translate r (translate r⁻¹ A)) by
    simpa only [untranslate] using hh
  refine h ?_ (ha.2 r hr) (hb.2 r (hab hr)) sub
  intro U x hu hx hv
  have e : translate r (insert x U) = insert (x * r) (translate r U) := by
    simp [translate]
  rw [e]
  apply step _ _ (by simpa [mem_translate] using hx)
  rw [← e, translated_size, translated_size, rooted_size hu, rooted_size hv]

theorem connected_antitone {a : Finset (FreeGroup ι) → ℝ} (ha : Submodular a)
    (hi : ∀ i U, a (U.map (shift i).toEmbedding) = a U)
    (hA : CayleyConnected A) (hB : CayleyConnected B) (hab : A ⊆ B) :
    F shift a B ≤ F shift a A :=
  connected_chain (F shift a) (fun _ _ => F_insert_le shift ha hi) hA hB hab

variable {L : Finset (FreeGroup ι ⊕ FreeGroup ι) → ℝ}

theorem connected_left (hl : Submodular L)
    (hi : ∀ i U, L (U.map (both i).toEmbedding) = L U)
    (V : Finset G) (ha : CayleyConnected A) (hb : CayleyConnected B) (hab : A ⊆ B) :
    F (both (ι := ι)) L (B.disjSum V) ≤ F (both (ι := ι)) L (A.disjSum V) := by
  refine connected_chain (fun U => F (both (ι := ι)) L (U.disjSum V)) ?_ ha hb hab
  intro U x hx hc
  have he : (insert x U).disjSum V = insert (Sum.inl x) (U.disjSum V) := by
    ext z
    cases z <;> simp
  dsimp only
  rw [he]
  apply F_insert_le both hl hi (by simpa using hx)
  rw [← he, size_both, size_both, hc]

theorem connected_right (hl : Submodular L)
    (hi : ∀ i U, L (U.map (both i).toEmbedding) = L U)
    (V : Finset G) (ha : CayleyConnected A) (hb : CayleyConnected B) (hab : A ⊆ B) :
    F (both (ι := ι)) L (V.disjSum B) ≤ F (both (ι := ι)) L (V.disjSum A) := by
  refine connected_chain (fun U => F (both (ι := ι)) L (V.disjSum U)) ?_ ha hb hab
  intro U x hx hc
  have he : V.disjSum (insert x U) = insert (Sum.inr x) (V.disjSum U) := by
    ext z
    cases z <;> simp
  dsimp only
  rw [he]
  apply F_insert_le both hl hi (by simpa using hx)
  rw [← he, size_both, size_both, hc]

end
end Entropy
