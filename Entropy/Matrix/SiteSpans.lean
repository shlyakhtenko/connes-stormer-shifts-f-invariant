import Entropy.Matrix.ProductCorrection
import Entropy.Matrix.Separated
namespace Entropy
open Filter Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (q : I → ℝ)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)


theorem block_site_generates (s : SiteUnits G I T)
    (hj : ∀ A i k, j A (single i k 1) = tensorWord s i k)
    (hd : Dense (⋃ A, Set.range (j A))) (hg : DenseRange (fun a => π a ξ)) :
    spansProduct (normalClosure π) ξ {x | ∃ g i k, x = π (s.unit g i k)} := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨g,i,k,rfl⟩
    exact normalClosure_contains π _
  intro P h1 hm hS
  have hw (A) (i k : Config A I) : P (π (j A (single i k 1))) := by
    rw [hj]
    apply Finset.noncommProd_induction A _ _ (fun x => P (π x))
    · intro a b ha hb
      rw [map_mul]
      exact hm _ _ ha hb
    · rw [map_one]; exact h1
    · intro g hg'
      rw [wordEntry,dif_pos hg']
      exact hS _ ⟨g,_,_,rfl⟩
  constructor
  · intro Q hQ
    have e : DenseRange _ := hg.comp hd.denseRange_val (by fun_prop)
    apply Dense.mono _ e
    rintro _ ⟨⟨b,hb⟩,rfl⟩
    change π b ξ ∈ Q
    obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hb
    clear hb
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X Y h k => rw [map_add,map_add,ContinuousLinearMap.add_apply]; exact Q.add_mem h k
    | h_std_basis i k z =>
      have h := hw A i k
      rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
        map_smul,map_smul,ContinuousLinearMap.smul_apply]
      exact Q.smul_mem z (hQ _ h)
  · intro b hb
    rw [normalClosure,VonNeumannAlgebra.commutant_commutant,commutant_iff]
    intro x
    refine hd.denseRange_val.induction_on (p := fun a => π a*b = b*π a)
      x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨a,ha⟩
    change π a*b = b*π a
    obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp ha
    clear ha
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X Y h k => rw [map_add,map_add,add_mul,mul_add,h,k]
    | h_std_basis i k z =>
      have h := hw A i k
      rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
        map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
      exact congrArg (fun a => z • a) (hb _ h)

end
end Entropy
