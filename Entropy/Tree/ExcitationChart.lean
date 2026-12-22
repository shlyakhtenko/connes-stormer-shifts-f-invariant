import Entropy.Tree.Excitations

namespace Entropy
open scoped InnerProductSpace
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V : Set G) (p : Set G → H →L[ℂ] H)
  (hV : V.Infinite) (hp : LocalProjection p)
  (hd : Dense (Submodule.span ℂ (excitationVectors V p) : Set H))
include hV hp hd

theorem vacant_fixed_iff (A : Set G) (ha : A ⊆ V) (hi : A.Infinite) (v : H) :
    p A v = v ↔ ∀ y ∈ A, vacantProjection V p y v = v := by
  classical
  have he (u w : H) (h : ∀ z ∈ excitationVectors V p, ⟪u,z⟫_ℂ = ⟪w,z⟫_ℂ) : u = w := by
    have e : innerSL ℂ u = innerSL ℂ w := ContinuousLinearMap.ext_on hd h
    exact ext_inner_right ℂ fun z => DFunLike.congr_fun e z
  constructor
  · intro h y hy
    apply he
    rintro z ⟨F,hF⟩
    rw [show ⟪vacantProjection V p y v,z⟫_ℂ = ⟪v,vacantProjection V p y z⟫_ℂ from
      Submodule.inner_starProjection_left_eq_right _ _ _]
    obtain ⟨h₁,h₂⟩ := vacant_on_vector V p hV hp hF (ha hy)
    by_cases hf : y ∈ F
    · rw [h₂ hf,inner_zero_right]
      conv_rhs => lhs; rw [← h]
      rw [hp.symm,(hF A ha hi).2 y hf hy,inner_zero_right]
    rw [h₁ hf]
  intro h
  apply he
  rintro z ⟨F,hF⟩
  rw [hp.symm]
  by_cases hf : Disjoint (↑F : Set G) A
  · rw [(hF A ha hi).1 hf]
  obtain ⟨y,hy,hy'⟩ := Set.not_disjoint_iff.mp hf
  have hz := (vacant_on_vector V p hV hp hF (ha hy')).2 hy
  rw [(hF A ha hi).2 y hy hy',inner_zero_right]
  conv_rhs => lhs; rw [← h y hy']
  rw [show ⟪vacantProjection V p y v,z⟫_ℂ = ⟪v,vacantProjection V p y z⟫_ℂ from
    Submodule.inner_starProjection_left_eq_right _ _ _,hz,inner_zero_right]

theorem excitation_chart : SiteChart V p (vacantProjection V p) := by
  refine ⟨fun y _ => Submodule.inner_starProjection_left_eq_right _,
    fun y _ v => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),
    ?_,?_,fun A _ _ => hp.symm A,fun A _ _ => hp.idem A,vacant_fixed_iff V p hV hp hd⟩
  · intro x hx y hy
    apply ContinuousLinearMap.ext_on hd
    rintro z ⟨F,hF⟩
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    obtain ⟨hx₁,hx₂⟩ := vacant_on_vector V p hV hp hF hx
    obtain ⟨hy₁,hy₂⟩ := vacant_on_vector V p hV hp hF hy
    by_cases a : x ∈ F <;> by_cases b : y ∈ F
    · rw [hx₂ a,hy₂ b,map_zero,map_zero]
    · rw [hy₁ b,hx₂ a,map_zero]
    · rw [hx₁ a,hy₂ b,map_zero]
    rw [hx₁ a,hy₁ b,hx₁ a]
  apply hd.mono
  intro v hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨F,hF⟩ := hz
    exact ⟨F,fun x hx => (vacant_on_vector V p hV hp hF hx).1⟩
  | zero => exact ⟨∅,by intros; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨F,hF⟩ := hx
    obtain ⟨K,hK⟩ := hy
    classical
    refine ⟨F ∪ K,fun a ha h => ?_⟩
    rw [map_add,hF a ha (fun h' => h (Finset.mem_union_left _ h')),
      hK a ha (fun h' => h (Finset.mem_union_right _ h'))]
  | smul r x _ hx =>
    obtain ⟨F,hF⟩ := hx
    exact ⟨F,fun a ha h => by rw [map_smul,hF a ha h]⟩

end
end Entropy
