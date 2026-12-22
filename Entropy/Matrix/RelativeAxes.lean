import Entropy.Matrix.RelativeOffset

namespace Entropy
noncomputable section
open WithLp ClosedSubmodule Complex
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (G : ClosedSubmodule ℝ (WithLp 2 (H × K)))

omit [CompleteSpace H] [CompleteSpace K] in
theorem graph_axis_left {x : H} {y : K}
    (a : toLp 2 (x,y) ∈ G) (b : toLp 2 (x,-y) ∈ G) : toLp 2 (x,0) ∈ G := by
  simpa only [← toLp_add, Prod.mk_add_mk, add_neg_cancel, ← toLp_smul, Prod.smul_mk,
    smul_zero, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using
    G.toSubmodule.smul_mem (2:ℝ)⁻¹ (G.add_mem a b)

omit [CompleteSpace H] [CompleteSpace K] in
theorem graph_axis_right {x : H} {y : K}
    (a : toLp 2 (x,y) ∈ G) (b : toLp 2 (x,-y) ∈ G) : toLp 2 (0,y) ∈ G := by
  simpa only [← toLp_sub, Prod.mk_sub_mk, sub_self, sub_zero] using
    G.sub_mem a (graph_axis_left G a b)

omit [CompleteSpace H] [CompleteSpace K] in
theorem graph_separating_axes (h : conjugateGraph G)
    (ha : ∀ x, toLp 2 (x,0) ∈ G → x = 0)
    (hb : ∀ y, toLp 2 (0,y) ∈ G → y = 0) : G ⊓ G.mulI = ⊥ := by
  refine bot_unique fun z hz => ClosedSubmodule.mem_bot.mpr ?_
  have he : toLp 2 (z.fst,-z.snd) ∈ G := graph_reflect_back G h hz.2
  exact congrArg (toLp 2) (Prod.ext (ha _ (graph_axis_left G hz.1 he))
    (hb _ (graph_axis_right G hz.1 he)))

attribute [local instance] vpGroup vpSpace
variable (B : VonNeumannAlgebra H) (v : H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "L" => relativeTomitaGraph B v ψ

theorem relative_graph_cyclic (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v)) :
    L ⊔ (L).mulI = ⊤ := by
  let P := L ⊔ (L).mulI
  have hr : conjugateGraph L := fun _ _ => relative_graph_rotate B v ψ
  have hl : L ≤ P := @le_sup_left _ _ L (L).mulI
  have hu : (L).mulI ≤ P := @le_sup_right _ _ L (L).mulI
  have hp (a : vnData B) : toLp 2 (a.val v,0) ∈ P ∧
      toLp 2 (0,ψ.gnsStarAlgHom (star a) (cyclicVector (M := vnData B) ψ)) ∈ P :=
    let h := relative_core_mem B v ψ a
    let h₁ := hl h
    let h₂ := hu (graph_reflect_mem L hr h)
    ⟨graph_axis_left P h₁ h₂,graph_axis_right P h₁ h₂⟩
  have hx (x : H) : toLp 2 (x,0) ∈ P :=
    hc.induction_on (p := fun u => toLp 2 (u,0) ∈ P) x
      (P.isClosed.preimage (show Continuous (fun u : H => toLp 2 (u,(0 : ψ.GNS))) from
        (WithLp.prod_continuous_toLp ..).comp (continuous_id.prodMk continuous_const)))
      (fun a => (hp a).1)
  have hy (y : ψ.GNS) : toLp 2 (0,y) ∈ P :=
    (cyclic_dense (M := vnData B) ψ).induction_on (p := fun u => toLp 2 (0,u) ∈ P) y
      (P.isClosed.preimage (show Continuous (fun u : ψ.GNS => toLp 2 ((0:H),u)) from
        (WithLp.prod_continuous_toLp ..).comp (continuous_const.prodMk continuous_id)))
      (fun a => by simpa only [star_star] using (hp (star a)).2)
  refine top_unique fun z _ => ?_
  simpa only [← toLp_add, Prod.mk_add_mk, add_zero, zero_add] using P.add_mem (hx z.fst) (hy z.snd)
end
end Entropy
