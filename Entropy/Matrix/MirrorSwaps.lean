import Entropy.Matrix.CenteredExcitations
import Entropy.Tree.SiteCommutation

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {G H I : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H) (X Y : I → H →L[ℂ] H) (supp : I → Finset G)

structure MirrorSwaps : Prop where
  sites : ∀ x y, x ≠ y → W x ≤ (W y).commutant
  independent : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ a ∈ W x, ∀ b ∈ W y,
    ⟪Ω,(a*b) Ω⟫_ℂ = ⟪Ω,a Ω⟫_ℂ * ⟪Ω,b Ω⟫_ℂ
  comm : N ≤ (sitesJoin W V).commutant
  left : ∀ j, ↑(supp j) ⊆ V → X j ∈ (sitesJoin W V).commutant
  extra : ∀ j, ↑(supp j) ⊆ V → X j ∈ N.commutant
  right : ∀ j, Y j ∈ sitesJoin W (supp j)
  mirror : ∀ j, ↑(supp j) ⊆ V → X j Ω = Y j Ω
  swap : ∀ x ∈ V, ∀ a ∈ W x, ∀ y ∈ V, x ≠ y →
    ∃ j, ↑(supp j) ⊆ ({x,y} : Set G) ∧ X j ∈ unitary (H →L[ℂ] H) ∧
      Y j ∈ unitary (H →L[ℂ] H) ∧ star (Y j) * a * Y j ∈ W y

omit [DecidableEq G] in
theorem mirror_block_commutes (A : Set G) (B : VonNeumannAlgebra H)
    (hc : ∀ j, ↑(supp j) ⊆ A → X j ∈ B.commutant ∧ Y j ∈ B.commutant)
    (q : H →L[ℂ] H) (hq : q ∈ B) : Commute (localMirror X Y supp A) q := by
  apply Commute.symm
  apply localMirror_commute X Y supp q Aᶜ _ A disjoint_compl_right
  intro j hj
  obtain ⟨hx,hy⟩ := hc j (Set.disjoint_compl_right_iff_subset.mp hj)
  have hs := B.toStarSubalgebra.star_mem' hq
  exact ⟨mem_commutant_iff.mp hx q hq,mem_commutant_iff.mp hy q hq,
    mem_commutant_iff.mp hx _ hs,mem_commutant_iff.mp hy _ hs⟩

theorem swap_fixed {a b : H →L[ℂ] H} (hb : b ∈ unitary (H →L[ℂ] H))
    (v : H) (hv : a v = b v) : (star b * a) v = v := by
  rw [ContinuousLinearMap.mul_apply,hv,← ContinuousLinearMap.mul_apply,hb.1,
    ContinuousLinearMap.one_apply]

theorem swap_inner {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (v w : H) : ⟪u v,u w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_apply,hu.1,ContinuousLinearMap.one_apply]

variable (h : MirrorSwaps W Ω V N X Y supp)
include h

theorem swap_copy (x : G) (hx : x ∈ V) (a : H →L[ℂ] H) (ha : a ∈ W x)
    (hc : ⟪Ω,a Ω⟫_ℂ = 0) (y : G) (hy : y ∈ V) :
    ∃ b ∈ W y, ⟪Ω,b Ω⟫_ℂ = 0 ∧ ‖b Ω‖ = ‖a Ω‖ ∧
      ∃ U ∈ unitary (H →L[ℂ] H), U (a Ω) = b Ω ∧ U ∈ N.commutant ∧
      (∀ A : Set G, x ∈ A → y ∈ A → ∀ v, localMirror X Y supp A v = v → U v = v) ∧
      ∀ F : Finset G, ↑F ⊆ V → x ∉ F → y ∉ F → U ∈ (sitesJoin W F).commutant := by
  by_cases e : x = y
  · subst y
    exact ⟨a,ha,hc,rfl,1,one_mem _,rfl,N.commutant.one_mem,fun _ _ _ _ _ => rfl,
      fun _ _ _ _ => (sitesJoin W _).commutant.one_mem⟩
  obtain ⟨j,hj,hu,hv,hb⟩ := h.swap x hx a ha y hy e
  have hs (A : Set G) (h₁ : x ∈ A) (h₂ : y ∈ A) : ↑(supp j) ⊆ A :=
    hj.trans (Set.insert_subset h₁ (Set.singleton_subset_iff.mpr h₂))
  have ht := hs V hx hy
  let U := star (Y j) * X j
  have hU : U ∈ unitary (H →L[ℂ] H) :=
    mul_mem (show star (Y j) ∈ unitary (H →L[ℂ] H) from
      ⟨by rw [star_star,hv.2],by rw [star_star,hv.1]⟩) hu
  have hf := swap_fixed hv Ω (h.mirror j ht)
  have he : U (a Ω) = (star (Y j) * a * Y j) Ω := by
    have h₁ : a ∈ sitesJoin W V := (sitesJoin_le W).mp le_rfl x hx ha
    unfold U
    rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (X j),
      ← mem_commutant_iff.mp (h.left j ht) a h₁,ContinuousLinearMap.mul_apply,h.mirror j ht,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  refine ⟨_,hb,?_,?_,U,hU,he,?_,?_,?_⟩
  · rw [← he,← hc]
    exact (congrArg (fun z => ⟪z,U (a Ω)⟫_ℂ) hf.symm).trans (swap_inner hU Ω _)
  · rw [← he,norm_eq_sqrt_re_inner (𝕜 := ℂ),swap_inner hU,norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  · exact N.commutant.mul_mem (N.commutant.toStarSubalgebra.star_mem'
      (vn_commute_flip h.comm (sitesJoin_mono W ht (h.right j)))) (h.extra j ht)
  · intro A h₁ h₂ v hv'
    exact swap_fixed hv v ((localMirror_fixed X Y supp A v).mp hv' j (hs A h₁ h₂))
  intro F hF h₁ h₂
  have hd : Disjoint (↑(supp j) : Set G) ↑F :=
    Set.disjoint_left.mpr (fun z hz hz' => hs (↑F : Set G)ᶜ h₁ h₂ hz hz')
  exact (sitesJoin W F).commutant.mul_mem ((sitesJoin W F).commutant.toStarSubalgebra.star_mem'
    (sitesJoin_commute W h.sites hd (h.right j))) (vn_commute_mono (sitesJoin_mono W hF) (h.left j ht))

theorem mirror_site_motions : SiteMotions W Ω V N (localMirror X Y supp) := by
  classical
  constructor
  · intro A hA _
    exact (localMirror_fixed X Y supp A Ω).mpr (fun j hj => h.mirror j (hj.trans hA))
  · intro A hA _
    exact mirror_block_commutes X Y supp A N (fun j hj =>
      ⟨h.extra j (hj.trans hA),vn_commute_flip h.comm (sitesJoin_mono W (hj.trans hA) (h.right j))⟩)
  · intro A hA _ F hF hd
    exact mirror_block_commutes X Y supp A (sitesJoin W F) (fun j hj =>
      ⟨vn_commute_mono (sitesJoin_mono W hF) (h.left j (hj.trans hA)),
        sitesJoin_commute W h.sites (hd.symm.mono_left hj) (h.right j)⟩)
  intro x hx a ha hc
  choose! b hb ho hn hu using swap_copy W Ω V N X Y supp h x hx a ha hc
  refine ⟨fun y => b y Ω,hn,?_,?_⟩
  · intro y hy z hz he
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply,h.independent y hy z hz he _ ((W y).toStarSubalgebra.star_mem'
        (hb y hy)) _ (hb z hz),ho z hz,mul_zero]
  intro A hA _ hx' y hy _
  obtain ⟨U,hU,he,hN,hf,ht⟩ := hu y (hA hy)
  exact ⟨U,hU,he,hf A hx' hy,fun q hq => (mem_commutant_iff.mp hN q hq).symm,
    fun F hF h₁ h₂ c hc => (mem_commutant_iff.mp (ht F hF h₁ h₂) c hc).symm⟩

end
end Entropy
