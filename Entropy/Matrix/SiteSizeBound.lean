import Entropy.Matrix.GeneralSites
namespace Entropy
open VonNeumannAlgebra Finset
noncomputable section
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def matrixSizeLE (k : ℕ) (A : VonNeumannAlgebra H) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
    (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)), representsFactor A f ∧ Fintype.card I ≤ k

theorem size_le_factor {k : ℕ} {A : VonNeumannAlgebra H} (h : matrixSizeLE k A) :
    matrixFactor A := by
  obtain ⟨I,fi,di,ni,f,hf,_⟩ := h
  exact ⟨I,fi,di,ni,f,hf⟩

theorem site_size_bound [Nontrivial H] [DecidableEq G] (v : H) (hv : ‖v‖ = 1)
    (W : G → VonNeumannAlgebra H) (k : ℕ) (hw : ∀ i, matrixSizeLE k (W i))
    (hc : ∀ i j, i ≠ j → W i ≤ (W j).commutant) (N : VonNeumannAlgebra H)
    (hn : N ≤ (sitesJoin W Set.univ).commutant) (A : Finset G) :
    ‖siteConditional v W A N‖ ≤ A.card * Real.log k := by
  have laws := general_site_laws v hv W (fun i => size_le_factor (hw i)) hc
  induction A using Finset.induction_on with
  | empty => simp [laws.empty]
  | @insert i A hi ih =>
    have hd : Disjoint ({i} : Finset G) A := by simpa
    have he := laws.chain {i} A N trivial hd (condition_sites W N hn _)
    rw [singleton_union] at he
    have hu : ‖siteConditional v W {i} (N ⊔ sitesJoin W A)‖ ≤ Real.log k := by
      obtain ⟨I,fi,di,ni,f,hf,hk⟩ := hw i
      have hj : sitesJoin W (↑({i} : Finset G)) = W i := by simp [sitesJoin]
      have hb := condition_disjoint W _ laws N hn (Finset.disjoint_coe.mpr hd)
      rw [hj] at hb
      rw [siteConditional,hj,factor_entropy_eq f hf v hv (vn_commute_flip hb),Real.norm_eq_abs]
      exact (abs_le.mpr (trace_conditional_bounds f v hv _ _)).trans
        (Real.log_le_log (by positivity) (by exact_mod_cast hk))
    rw [he,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih hu)
end
end Entropy
