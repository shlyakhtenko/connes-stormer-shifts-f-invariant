import Entropy.Matrix.StateImplementer

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (m : ModularModel (vnData M) H)
  (ha : ∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x)

def spectralVectors : Set H :=
  {v | ∃ (e : H →L[ℂ] H), e ∈ M ∧ ∃ d : ℝ, 0 < d ∧
    m.J (star e m.ξ) = (d : ℂ) • e m.ξ ∧ v = e m.ξ}

include ha in
theorem spectral_conjugation
    (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H))
    {a : H →L[ℂ] H} {c : ℝ} (hc : 0 < c) (he : stateEigen M m.ξ (c^2) a) :
    m.J (star a m.ξ) = (c : ℂ) • a m.ξ := by
  apply ext_inner_left ℂ
  intro x
  refine closure_minimal (s := (Submodule.span ℂ (spectralVectors m) : Set H))
    (t := {v | ⟪v,m.J (star a m.ξ)⟫_ℂ = ⟪v,(c : ℂ) • a m.ξ⟫_ℂ})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) (hd x)
  intro v hv
  change ⟪v,m.J (star a m.ξ)⟫_ℂ = ⟪v,(c : ℂ) • a m.ξ⟫_ℂ
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left,inner_add_left,hx,hy]
  | smul r x _ hx => rw [inner_smul_left,inner_smul_left,hx]
  | mem v hv =>
    obtain ⟨e,hem,d,hdp,hj,rfl⟩ := hv
    have hem' := modular_eigen m ha e hem d hj
    have hf : (d : ℂ) • m.J (e m.ξ) = star e m.ξ := by
      simpa only [m.invol,map_smulₛₗ,Complex.conj_ofReal] using (congrArg m.J hj).symm
    have ht := eigen_adjoint M m.ξ hem' a he.1
    change ⟪m.ξ,a (star e m.ξ)⟫_ℂ = _ * ⟪m.ξ,star e (a m.ξ)⟫_ℂ at ht
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right] at ht
    rw [conjugation_inner,inner_smul_right]
    apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hdp.ne')
    rw [← inner_smul_right,hf,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.star_eq_adjoint,ht]
    by_cases h : c^2 = d^2
    · have : c = d := by nlinarith
      rw [this,Complex.ofReal_pow,pow_two,mul_assoc]
    rw [eigen_orthogonal m.ξ M hem' he h,mul_zero,mul_zero,mul_zero]

theorem spectral_cyclic (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H)) :
    DenseRange (fun a : M.toStarSubalgebra => a.val m.ξ) := by
  let f : M.toStarSubalgebra →ₗ[ℂ] H :=
    { toFun := fun a => a.val m.ξ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : Submodule.span ℂ (spectralVectors m) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,_,_,_,rfl⟩
    exact ⟨⟨e,he⟩,rfl⟩
  exact Dense.mono (show (Submodule.span ℂ (spectralVectors m) : Set H) ⊆ Set.range f from h) hd

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} (n : ModularModel (vnData N) K)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)

theorem state_eigen_transport
    (hs : ∀ a, vecForm n.ξ (θ a).val = vecForm m.ξ a.val)
    (a : M.toStarSubalgebra) {t : ℝ} (he : stateEigen M m.ξ t a.val) :
    stateEigen N n.ξ t (θ a).val := by
  refine ⟨(θ a).property,?_⟩
  intro b hb
  obtain ⟨u,hu⟩ := θ.surjective ⟨b,hb⟩
  have h : (θ u).val = b := congrArg Subtype.val hu
  rw [← h]
  have h₁ := hs (a*u)
  have h₂ := hs (u*a)
  rw [map_mul] at h₁ h₂
  exact h₁.trans ((he.2 u.val u.property).trans (congrArg ((t : ℂ) * ·) h₂.symm))

include ha in
theorem spectral_implementer
    (hb : ∀ (b : N.toStarSubalgebra) y, n.act b y = b.val y)
    (hd : Dense (Submodule.span ℂ (spectralVectors m) : Set H))
    (hk : Dense (Submodule.span ℂ (spectralVectors n) : Set K))
    (hs : ∀ a, vecForm n.ξ (θ a).val = vecForm m.ξ a.val) :
    ∃ U : H ≃ₗᵢ[ℂ] K, U m.ξ = n.ξ ∧
      (∀ (a : M.toStarSubalgebra) z, U (a.val z) = (θ a).val (U z)) ∧
      ∀ z, U (m.J z) = n.J (U z) := by
  obtain ⟨U,hξ,hu⟩ := state_implementer m.ξ n.ξ θ
    (spectral_cyclic m hd) (spectral_cyclic n hk) hs
  refine ⟨U,hξ,hu,?_⟩
  have hJ : ∀ v ∈ spectralVectors m, U (m.J v) = n.J (U v) := by
    rintro _ ⟨e,hem,d,hdp,hj,rfl⟩
    let a : M.toStarSubalgebra := ⟨e,hem⟩
    have he := state_eigen_transport m n θ hs a (modular_eigen m ha e hem d hj)
    have hy := spectral_conjugation n hb hk hdp he
    have hx : (d : ℂ) • m.J (a.val m.ξ) = (star a).val m.ξ := by
      simpa only [m.invol,map_smulₛₗ,Complex.conj_ofReal] using (congrArg m.J hj).symm
    have ht : (d : ℂ) • n.J ((θ a).val n.ξ) = (star (θ a)).val n.ξ := by
      simpa only [n.invol,map_smulₛₗ,Complex.conj_ofReal] using (congrArg n.J hy).symm
    change U (m.J (a.val m.ξ)) = n.J (U (a.val m.ξ))
    apply smul_right_injective K (show (d : ℂ) ≠ 0 by exact_mod_cast hdp.ne')
    dsimp only
    rw [← map_smul,hx,hu,hu,hξ,map_star,ht]
  intro z
  apply ext_inner_left ℂ
  intro w
  obtain ⟨x,rfl⟩ := U.surjective w
  refine closure_minimal (s := (Submodule.span ℂ (spectralVectors m) : Set H))
    (t := {v | ⟪U v,U (m.J z)⟫_ℂ = ⟪U v,n.J (U z)⟫_ℂ})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) (hd x)
  intro v hv
  change ⟪U v,U (m.J z)⟫_ℂ = ⟪U v,n.J (U z)⟫_ℂ
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,inner_add_left,inner_add_left,hx,hy]
  | smul r x _ hx => rw [map_smul,inner_smul_left,inner_smul_left,hx]
  | mem v hv =>
    rw [U.inner_map_map,conjugation_inner m,conjugation_inner n,← hJ v hv,U.inner_map_map]

open Matrix
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I]
  {T : AlgebraData} (π : T →⋆ₐ[ℂ] (H →L[ℂ] H))
  (q : I → ℝ) (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
  (s : ModularModel (vnData (normalClosure π)) H)

theorem product_spectral_span (hp : ∀ i, 0 < q i)
    (hd : Dense (⋃ A, Set.range (j A))) (hg : DenseRange (fun a => π a s.ξ))
    (he : ∀ A X, s.J (π (j A X) s.ξ) = π (j A (weightedStar (blockWeight q) X)) s.ξ) :
    Dense (Submodule.span ℂ (spectralVectors s) : Set H) := by
  have hd' := hg.comp hd.denseRange_val (by fun_prop)
  refine Dense.mono ?_ hd'
  rintro _ ⟨⟨b,hb⟩,rfl⟩
  obtain ⟨A,X,rfl⟩ := Set.mem_iUnion.mp hb
  change π (j A X) s.ξ ∈ Submodule.span ℂ (spectralVectors s)
  clear hb
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    rw [map_add,map_add,ContinuousLinearMap.add_apply]
    exact Submodule.add_mem _ hX hY
  | h_std_basis i k z =>
    have hz : single i k z = z • single i k (1 : ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,ContinuousLinearMap.smul_apply]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    have hpos (l : Config A I) : 0 < blockWeight q l := Finset.prod_pos fun g _ => hp _
    refine ⟨π (j A (single i k 1)),(normalInclusion π _).property,
      _,div_pos (hpos i) (hpos k),?_,rfl⟩
    rw [← map_star,← map_star,star_eq_conjTranspose,conjTranspose_single,star_one,
      he,weightedStar_single,map_one,mul_one,map_smul,map_smul,ContinuousLinearMap.smul_apply,
      Complex.ofReal_div]

end
end Entropy
