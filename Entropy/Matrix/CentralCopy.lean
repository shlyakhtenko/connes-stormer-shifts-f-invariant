import Entropy.Matrix.MirrorMASA

namespace Entropy
open VonNeumannAlgebra Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {N : VonNeumannAlgebra H} (m : ModularModel (vnData N) H)
  (ha : ∀ (a : N.toStarSubalgebra) x, m.act a x = a.val x)

include ha in
theorem copy_coefficient (a : H →L[ℂ] H) (h : a ∈ stateCentralizer N m.ξ)
    (x : H →L[ℂ] H) (hx : x ∈ N) (c : ℝ) (hc : 0 < c)
    (he : m.J (star x m.ξ) = (c : ℂ) • x m.ξ) :
    ⟪star x m.ξ,m.J (star a m.ξ)⟫_ℂ = ⟪star x m.ξ,a m.ξ⟫_ℂ := by
  obtain ⟨ha',ht⟩ := (stateCentralizer_iff N m.ξ a).mp h
  have heig := (modular_eigen m ha x hx c he).2 a ha'
  change ⟪m.ξ,x (a m.ξ)⟫_ℂ = _ * ⟪m.ξ,a (x m.ξ)⟫_ℂ at heig
  rw [ht x hx] at heig
  rw [conjugation_inner,he,inner_smul_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,ht x hx]
  by_cases e : c = 1
  · simp [e]
  have hn : c^2 ≠ 1 := fun h => e (by nlinarith)
  have hz := sub_eq_zero.mpr heig
  rw [← one_sub_mul] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (Ne.symm (show ((c^2 : ℝ) : ℂ) ≠ 1 by exact_mod_cast hn)))
  rw [hz',mul_zero]

open Matrix
variable {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  (q : I → ℝ) (hq : ∀ i, 0 < q i)
  (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (s : ModularModel (vnData (normalClosure π)) H)
  (hs : ∀ (a : (normalClosure π).toStarSubalgebra) x, s.act a x = a.val x)
  (he : ∀ A X, s.J (π (j A X) s.ξ) = π (j A (weightedStar (blockWeight q) X)) s.ξ)


include hs he hq in
theorem central_copy (hd : Dense (⋃ A, Set.range (j A))) (hc : DenseRange (fun x => π x s.ξ))
    (a : H →L[ℂ] H) (h : a ∈ stateCentralizer (normalClosure π) s.ξ) :
    mirror s (star a) s.ξ = a s.ξ := by
  rw [mirror_apply,s.fixed]
  apply ext_inner_left ℂ
  intro u
  have hπ : Continuous π := by fun_prop
  have hr := hc.comp hd.denseRange_val (by fun_prop)
  refine hr.induction_on (p := fun w => ⟪w,s.J (star a s.ξ)⟫_ℂ = ⟪w,a s.ξ⟫_ℂ)
    u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨b,hb⟩
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hb
  change ⟪π (j A X) s.ξ,s.J (star a s.ξ)⟫_ℂ = ⟪π (j A X) s.ξ,a s.ξ⟫_ℂ
  clear hb
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp [hX,hY]
  | h_std_basis i k z =>
    have hp (w : Config A I) : 0 < blockWeight q w :=
      Finset.prod_pos fun t _ => hq _
    have hs' : star (π (j A (single k i 1))) = π (j A (single i k 1)) := by
      rw [← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one]
    have h' := copy_coefficient s hs a h (π (j A (single k i 1)))
      (normalInclusion π _).property _ (div_pos (hp k) (hp i)) (by
        rw [hs',he,weightedStar_single,map_one,mul_one,map_smul,map_smul,
          ContinuousLinearMap.smul_apply,Complex.ofReal_div])
    rw [hs'] at h'
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_left,h']

end
end Entropy
