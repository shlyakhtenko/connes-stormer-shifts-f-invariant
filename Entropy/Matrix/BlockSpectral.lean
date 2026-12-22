import Entropy.Matrix.SpatialExtension
namespace Entropy
open Filter Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {H G I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (q : I → ℝ)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)

variable {Λ : Type} [Group Λ] (d : Λ →* ℝ)
  (hd : Dense (⋃ A, Set.range (j A)))
  (he : ∀ A i k, ∃ g, stateEigen (normalClosure π) ξ (d g) (π (j A (single i k 1))))

include hd he in
theorem block_total (hg : DenseRange (fun a => π a ξ)) :
    spectralTotal d (normalClosure π) ξ := by
  intro P hP
  have e : DenseRange _ := hg.comp hd.denseRange_val (by fun_prop)
  apply Dense.mono _ e
  rintro _ ⟨⟨b,hb⟩,rfl⟩
  change π b ξ ∈ P
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hb
  clear hb
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y h k => rw [map_add,map_add,ContinuousLinearMap.add_apply]; exact P.add_mem h k
  | h_std_basis i k z =>
    obtain ⟨g,h⟩ := he A i k
    rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
      map_smul,map_smul,ContinuousLinearMap.smul_apply]
    exact P.smul_mem z (hP g ⟨_,h⟩)

include hd he in
theorem block_generates : spectralGenerates d (normalClosure π) ξ := by
  intro b hb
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
    obtain ⟨g,h⟩ := he A i k
    rw [show single i k z = z • single i k (1 : ℂ) by rw [Matrix.smul_single,smul_eq_mul,mul_one],
      map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
    exact congrArg (fun a => z • a) (hb g ⟨_,h⟩)

end
end Entropy
