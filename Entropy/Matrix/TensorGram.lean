import Entropy.Matrix.TensorDensity

namespace Entropy
open UniformSpace
open scoped InnerProductSpace TensorProduct
noncomputable section
set_option maxHeartbeats 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]


theorem tensor_gram_unitary {I J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x : I → E) (y : J → F) (T : J → E → H)
    (hx : DenseRange x) (hy : DenseRange y) (hc : ∀ j, Continuous (T j))
    (hd : Dense (Submodule.span ℂ (Set.range (fun i : I × J => T i.2 (x i.1))) : Set H))
    (hg : ∀ i k j l, ⟪T j (x i),T l (x k)⟫_ℂ = ⟪x i,x k⟫_ℂ * ⟪y j,y l⟫_ℂ) :
    ∃ U : Completion (E ⊗[ℂ] F) ≃ₗᵢ[ℂ] H, ∀ u j, U ↑(u ⊗ₜ[ℂ] y j) = T j u := by
  let z := fun i : I × J => (↑(x i.1 ⊗ₜ[ℂ] y i.2) : Completion (E ⊗[ℂ] F))
  have he : ∀ i k, ⟪z i,z k⟫_ℂ = ⟪T i.2 (x i.1),T k.2 (x k.1)⟫_ℂ := by
    intro i k
    unfold z
    rw [Completion.inner_coe,TensorProduct.inner_tmul,hg]
  obtain ⟨U,hU⟩ := gram_unitary z _ (dense_tensor_span x y hx hy) hd he
  refine ⟨U,fun u j => ?_⟩
  refine hx.induction_on u ?_ (fun i => hU (i,j))
  exact isClosed_eq (U.continuous.comp ((Completion.continuous_coe _).comp
    (continuous_tensor_left (y j)))) (hc j)

end
end Entropy
