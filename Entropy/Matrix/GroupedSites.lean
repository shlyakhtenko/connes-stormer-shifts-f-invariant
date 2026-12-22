import Entropy.Matrix.AveragedTree
import Entropy.Matrix.SplitSites
namespace Entropy
open VonNeumannAlgebra Finset
noncomputable section
variable {G K H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem size_join {A B : VonNeumannAlgebra H} {d b : ℕ} (ha : matrixSizeLE d A)
    (hb : matrixSizeLE b B) (hc : A ≤ B.commutant) : matrixSizeLE (d*b) (A ⊔ B) := by
  obtain ⟨I,fi,di,ni,f,hf,hi⟩ := ha
  obtain ⟨J,fj,dj,nj,g,hg,hj⟩ := hb
  obtain ⟨q,hq,_⟩ := commuting_join hc f g hf hg
  exact ⟨I × J,inferInstance,inferInstance,inferInstance,q,hq,
    by rw [Fintype.card_prod]; exact Nat.mul_le_mul hi hj⟩

theorem size_finite_join (W : G → VonNeumannAlgebra H) {d : ℕ} (hw : ∀ i, matrixSizeLE d (W i))
    (hc : ∀ i j, i ≠ j → W i ≤ (W j).commutant) (A : Finset G) (ha : A.Nonempty) :
    matrixSizeLE (d ^ A.card) (sitesJoin W A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at ha
  | @insert i A hi ih =>
    have he : sitesJoin W {i} = W i := by simp [sitesJoin]
    rcases A.eq_empty_or_nonempty with rfl|h
    · simpa [sitesJoin] using hw i
    rw [card_insert_of_notMem hi,pow_succ',coe_insert,← Set.singleton_union,sitesJoin_union]
    exact size_join (he.symm ▸ hw i) (ih h)
      (sitesJoin_commute W hc (Set.disjoint_singleton_left.mpr hi))

theorem grouped_join (W : G → VonNeumannAlgebra H) (B : K → Finset G) (A : Set K) :
    sitesJoin (fun i => sitesJoin W (B i)) A = sitesJoin W (⋃ i ∈ A, (B i : Set G)) := by
  apply le_antisymm
  · exact (sitesJoin_le _).mpr fun i hi => sitesJoin_mono W (fun _ hx => Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩)
  apply (sitesJoin_le W).mpr
  intro x hx
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  exact ((sitesJoin_le W).mp (le_refl (sitesJoin W (B i))) x hx).trans
    ((sitesJoin_le (fun i => sitesJoin W (B i))).mp le_rfl i hi)

theorem grouped_finite_join [DecidableEq G] (W : G → VonNeumannAlgebra H)
    (B : K → Finset G) (A : Finset K) :
    sitesJoin (fun i => sitesJoin W (B i)) A = sitesJoin W (A.biUnion B) := by
  rw [grouped_join]
  congr 1
  ext x
  simp

theorem diagonal_commutes (X Y : G → VonNeumannAlgebra H)
    (cx : ∀ i k, i ≠ k → X i ≤ (X k).commutant)
    (cy : ∀ i k, i ≠ k → Y i ≤ (Y k).commutant)
    (cc : ∀ i k, X i ≤ (Y k).commutant) (i k : G) (h : i ≠ k) :
    X i ⊔ Y i ≤ (X k ⊔ Y k).commutant := by
  apply sup_le
  · exact vn_commute_flip (sup_le (vn_commute_flip (cx i k h)) (vn_commute_flip (cc i k)))
  exact vn_commute_flip (sup_le (cc k i) (vn_commute_flip (cy i k h)))
end
end Entropy
