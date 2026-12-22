import Entropy.Matrix.SiteIntegral

namespace Entropy
open WithLp
open scoped InnerProductSpace
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] {M : AlgebraData} (π : M →⋆ₐ[ℂ] (H →L[ℂ] H))
  (v : H) (w : I → H)

local notation "K" => PiLp 2 (fun _ : Option I => H)

def mixedTuple (x : H →L[ℂ] H) : K :=
  toLp 2 (fun i => Option.casesOn i (x v) (fun j => star x (w j)))

def mixedOrbit : M →ₗ[ℝ] K where
  toFun x := mixedTuple v w (π x)
  map_add' x y := by
    ext i
    cases i <;> simp [mixedTuple]
  map_smul' t x := by
    change mixedTuple v w (π ((t : ℂ) • x)) = (t : ℂ) • mixedTuple v w (π x)
    rw [map_smul]
    ext i
    cases i <;> simp [mixedTuple]

def probeTuple (v : H) (w : I → H) : K := toLp 2 (fun i => Option.casesOn i v w)

theorem mixed_pairing (x : H →L[ℂ] H) (z : K) :
    (⟪mixedTuple v w x,z⟫_ℂ).re =
      (⟪amplify x (probeTuple v (fun j => z (some j))),probeTuple (z none) w⟫_ℂ).re := by
  simp only [PiLp.inner_apply,Fintype.sum_option,Complex.add_re,Complex.re_sum,
    mixedTuple,probeTuple,amplify_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact inner_re_symm (𝕜 := ℂ) (w i) (x (z (some i)))

theorem mixed_closure (x : H →L[ℂ] H) (hx : x ∈ normalClosure π) :
    mixedTuple v w x ∈ closure (Set.range fun a => mixedTuple v w (π a)) := by
  letI := InnerProductSpace.rclikeToReal ℂ K
  let D := LinearMap.range (mixedOrbit π v w)
  change mixedTuple v w x ∈ D.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
  intro z hz
  change (⟪mixedTuple v w x,z⟫_ℂ).re = 0
  rw [mixed_pairing]
  apply finite_vector_transfer π _ x hx
    (p := fun y => (⟪y,probeTuple (z none) w⟫_ℂ).re = 0)
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro a
    rw [← mixed_pairing]
    exact (Submodule.mem_orthogonal D z).mp hz _ ⟨a,rfl⟩

end
end Entropy
