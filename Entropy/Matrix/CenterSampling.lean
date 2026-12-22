import Entropy.Matrix.CenterAction
import Entropy.Matrix.PinchedGenerating
import Entropy.Matrix.TensorSampling

namespace Entropy
open Matrix Finset
noncomputable section
variable {I K G : Type} [DecidableEq G] [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
  {T : AlgebraData} [Nontrivial T] (S : TensorSystem G T)
  (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base)

theorem tensor_word_induction (p : T → Prop) (hc : IsClosed {x | p x}) (h0 : p 0)
    (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (c : ℂ) x, p x → p (c • x))
    (he : ∀ A (i k : Config A I), p (tensorWord (localUnits S.site S.commute (baseHom S b)) i k))
    (x : T) : p x := by
  have hd : Dense (localElements S) := S.dense
  refine hd.denseRange_val.induction_on (p := p) x hc ?_
  rintro ⟨y,hy⟩
  obtain ⟨A,a,rfl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨w,hw⟩ := full_block_equiv S b A
  obtain ⟨X,rfl⟩ := w.surjective a
  change p (S.incl A (w X))
  clear hy
  induction X using Matrix.induction_on' with
  | h_zero => simpa using h0
  | h_add x y hx hy => rw [map_add,map_add]; exact ha _ _ hx hy
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,hw]
    exact hs z _ (he A i k)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (s : I → I) (π : T →⋆ₐ[ℂ] (H →L[ℂ] H)) (P Q : Channel T T)
  (hP : ∀ A (i k : Config A I),
    P (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      tensorWord (labelUnits s S b) i k)
  (hQ : ∀ A (i k : Config A I),
    Q (tensorWord (localUnits S.site S.commute (baseHom S b)) i k) =
      if i = k then labelEvent s S b i else 0)

include hP hQ in
theorem pinching_sampling (x : T) : P (Q x) = Q x := by
  refine word_channel_unique S b (P.comp Q) Q ?_ x
  intro A i k
  rw [channel_comp_apply,hQ]
  split
  · rw [labelEvent,map_sum]
    apply sum_congr rfl
    intro t _
    split
    · rw [hP,label_word_apply,if_pos rfl]
    · rw [map_zero]
  · rw [map_zero]

include hP hQ in
theorem center_sampling (φ : Channel T (vnData (pinchedClosure π P)))
    (hφ : ∀ x, (φ x : (pinchedClosure π P).toStarSubalgebra).val = π (P x)) :
    let N := pinchedClosure π P
    ∃ ψ : Channel T (vnData (vnCenter N)), ∀ x, centerEmbedding N (ψ x) = φ (Q x) := by
  intro N
  refine lift_channel (M := vnData (vnCenter N)) (N := vnData N) (centerEmbedding N)
    (center_embedding_injective N) (φ.comp Q) ?_
  intro x
  apply (center_embedding_range N (φ (Q x))).mpr
  intro a
  have hc : Continuous π := by fun_prop
  have hd := channel_continuous Q
  apply Subtype.ext
  change (φ (Q x) : N.toStarSubalgebra).val * a.val = a.val * (φ (Q x) : N.toStarSubalgebra).val
  rw [hφ,pinching_sampling S b s P Q hP hQ]
  refine tensor_word_induction S b (fun y => Commute (π (Q y)) a.val)
    (isClosed_eq (show Continuous (fun y => π (Q y) * a.val) by fun_prop)
      (show Continuous (fun y => a.val * π (Q y)) by fun_prop)) ?_ ?_ ?_ ?_ x
  · dsimp only
    rw [map_zero,map_zero]; exact Commute.zero_left _
  · intro u v hu hv
    rw [map_add,map_add]; exact hu.add_left hv
  · intro c u hu
    rw [map_smul,map_smul]; exact hu.smul_left c
  · intro A i k
    rw [hQ]
    split
    · exact (pinched_event_commutes S b s π P hP a.val a.property A i).symm
    · rw [map_zero]; exact Commute.zero_left _

end
end Entropy
