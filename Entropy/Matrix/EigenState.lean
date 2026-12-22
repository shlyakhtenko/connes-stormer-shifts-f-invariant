import Entropy.Matrix.EigenCommute

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (ξ : H)

def eigenSpanState : Prop :=
  ⟪ξ,ξ⟫_ℂ = 1 ∧ Dense (Submodule.span ℂ (eigenVectors M ξ) : Set H)

def realizesEigenState (m : ModularModel (vnData M) H) : Prop :=
  m.ξ = ξ ∧ (∀ (a : M.toStarSubalgebra) x, m.act a x = a.val x) ∧
    Dense (Submodule.span ℂ (spectralVectors m) : Set H)

theorem eigen_state_model_iff : eigenSpanState M ξ ↔
    ∃ m : ModularModel (vnData M) H, realizesEigenState M ξ m := by
  constructor
  · rintro ⟨hn,hd⟩
    obtain ⟨J,hf,hi,ha,he⟩ := eigen_conjugation M ξ hd
    let m : ModularModel (vnData M) H := {
      ξ := ξ
      norm := hn
      act := {
        toFun := fun a => a.val.toLinearMap
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
      one := by intros; rfl
      mul := by intros; rfl
      adjoint := by
        intro a x y
        change ⟪x,(star a.val) y⟫_ℂ = ⟪a.val x,y⟫_ℂ
        rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
      J := J
      invol := hi
      anti := ha
      fixed := hf
      commute := fun a b => eigen_commute_all M ξ J hi ha he hd hf a.property b.property }
    refine ⟨m,rfl,fun _ _ => rfl,Dense.mono (Submodule.span_mono ?_) hd⟩
    rintro _ ⟨a,c,hc,hx,rfl⟩
    refine ⟨a,hx.1,c,hc,?_,rfl⟩
    change J (star a ξ) = (c : ℂ) • a ξ
    rw [he _ _ (inv_pos.mpr hc) (reciprocal_eigen M ξ hc hx),star_star,
      Complex.ofReal_inv,inv_inv]
  rintro ⟨m,rfl,ha,hd⟩
  refine ⟨m.norm,Dense.mono (Submodule.span_mono ?_) hd⟩
  rintro _ ⟨a,ha',c,hc,hj,rfl⟩
  exact ⟨a,c,hc,modular_eigen m ha a ha' c hj,rfl⟩

theorem trace_eigen_span (hn : ⟪ξ,ξ⟫_ℂ = 1)
    (hd : DenseRange (fun a : M.toStarSubalgebra => a.val ξ))
    (ht : ∀ a ∈ M, ∀ b ∈ M, vecForm ξ (a*b) = vecForm ξ (b*a)) :
    eigenSpanState M ξ := by
  refine ⟨hn,Dense.mono ?_ hd⟩
  rintro _ ⟨a,rfl⟩
  apply Submodule.subset_span
  refine ⟨a.val,1,one_pos,⟨a.property,?_⟩,rfl⟩
  intro b hb
  simpa using ht a.val a.property b hb

end
end Entropy
