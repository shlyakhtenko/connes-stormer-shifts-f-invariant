import Entropy.Matrix.CenteredDensity
import Entropy.Tree.ExcitationChart
import Entropy.Tree.InfiniteMotion

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {G H : Type} [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H) (p : Set G → H →L[ℂ] H)

structure SiteMotions : Prop where
  vacuum : ∀ A ⊆ V, A.Infinite → p A Ω = Ω
  multiplicity : ∀ A ⊆ V, A.Infinite → ∀ q ∈ N, Commute (p A) q
  outside : ∀ A ⊆ V, A.Infinite → ∀ F : Finset G, ↑F ⊆ V → Disjoint (↑F : Set G) A →
    ∀ b ∈ sitesJoin W F, Commute (p A) b
  move : ∀ x ∈ V, ∀ a ∈ W x, ⟪Ω,a Ω⟫_ℂ = 0 →
    ∃ w : G → H, (∀ y ∈ V, ‖w y‖ = ‖a Ω‖) ∧
      (∀ y ∈ V, ∀ z ∈ V, y ≠ z → ⟪w y,w z⟫_ℂ = 0) ∧
      ∀ A ⊆ V, A.Infinite → x ∈ A → ∀ y ∈ A, x ≠ y →
      ∃ U ∈ unitary (H →L[ℂ] H), U (a Ω) = w y ∧ (∀ v, p A v = v → U v = v) ∧
        (∀ q ∈ N, Commute U q) ∧ ∀ F : Finset G, ↑F ⊆ V → x ∉ F → y ∉ F →
          ∀ b ∈ sitesJoin W F, Commute U b

variable (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant) (hp : LocalProjection p)
  (h : SiteMotions W Ω V N p)
include hs hp h

theorem centered_excitation {F : Finset G} (hf : ↑F ⊆ V)
    {b q : H →L[ℂ] H} (hb : CenteredWord W Ω F b) (hq : q ∈ N) :
    hasExcitations V p F (q (b Ω)) := by
  intro A hA hi
  constructor
  · intro hd
    rw [← ContinuousLinearMap.mul_apply,(h.multiplicity A hA hi q hq).eq,
      ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (p A),
      (h.outside A hA hi F hf hd b (centered_inside W Ω hb)).eq,
      ContinuousLinearMap.mul_apply,h.vacuum A hA hi]
  intro x hx hxA
  obtain ⟨a,ha,hz,c,hc,rfl⟩ := centered_extract W Ω hs hb x hx
  obtain ⟨w,hn,ho,hm⟩ := h.move x (hf hx) a ha hz
  have hf' : (↑(F.erase x) : Set G) ⊆ V := fun _ ht => hf (Finset.mem_of_mem_erase ht)
  have hca : Commute a c := by
    have hle : sitesJoin W (F.erase x) ≤ (W x).commutant :=
      (sitesJoin_le W).mpr fun j hj => hs j x (Finset.ne_of_mem_erase hj)
    exact mem_commutant_iff.mp (hle (centered_inside W Ω hc)) a ha
  rw [hca.eq,ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply q c]
  refine infinite_motion_kills _ (hp.symm A) (hp.idem A) _ _ (A \ ↑F) (hi.diff F.finite_toSet)
    w (fun y hy => hn y (hA hy.1)) (fun y hy z hz => ho y (hA hy.1) z (hA hz.1)) ?_
  intro y hy
  obtain ⟨U,hu,he,hu',hN,hC⟩ := hm A hA hi hxA y hy.1 (fun eq => hy.2 (eq ▸ hx))
  have huq := (hN q hq).mul_right (hC (F.erase x) hf' (Finset.notMem_erase _ _)
    (fun hy' => hy.2 (Finset.mem_of_mem_erase hy')) c (centered_inside W Ω hc))
  exact ⟨U,hu,by rw [← ContinuousLinearMap.mul_apply,huq.eq,ContinuousLinearMap.mul_apply,he],hu'⟩

theorem cyclic_site_chart (hΩ : ‖Ω‖ = 1) (hV : V.Infinite)
    (hn : N ≤ (sitesJoin W V).commutant)
    (hd : DenseRange (fun a : (N ⊔ sitesJoin W V).toStarSubalgebra => a.val Ω)) :
    SiteChart V p (vacantProjection V p) := by
  apply excitation_chart V p hV hp
  apply (centered_dense W Ω V N hΩ hs hn hd).mono
  apply Submodule.span_mono
  rintro _ ⟨F,hF,b,hb,q,hq,rfl⟩
  exact ⟨F,centered_excitation W Ω V N p hs hp h hF hb hq⟩

end
end Entropy
