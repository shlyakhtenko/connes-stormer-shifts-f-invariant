import Entropy.Matrix.CyclicSubspaces

namespace Entropy
open VonNeumannAlgebra Filter Topology
noncomputable section
variable {H G A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (X Y : A → (H →L[ℂ] H))

def mirrorSpace (S : Set A) : Submodule ℂ H where
  carrier := {x | ∀ a ∈ S, X a x = Y a x}
  zero_mem' := fun a _ => by simp
  add_mem' := fun {x y} hx hy a ha => by rw [map_add,map_add,hx a ha,hy a ha]
  smul_mem' := fun c x hx a ha => by rw [map_smul,map_smul,hx a ha]

omit [CompleteSpace H] in
theorem mirror_closed (S : Set A) : IsClosed (mirrorSpace X Y S : Set H) := by
  change IsClosed {x | ∀ a ∈ S, X a x = Y a x}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (X a).continuous (Y a).continuous

instance mirrorComplete (S : Set A) : CompleteSpace (mirrorSpace X Y S) :=
  (mirror_closed X Y S).completeSpace_coe

def mirrorProjection (S : Set A) := (mirrorSpace X Y S).starProjection

omit [CompleteSpace H] in
theorem mirror_invariant (S : Set A) (b : H →L[ℂ] H)
    (hx : ∀ a ∈ S, Commute b (X a)) (hy : ∀ a ∈ S, Commute b (Y a)) :
    Set.MapsTo b (mirrorSpace X Y S : Set H) (mirrorSpace X Y S : Set H) := by
  intro x he a ha
  rw [← ContinuousLinearMap.mul_apply,← (hx a ha).eq,ContinuousLinearMap.mul_apply,
    show X a x = Y a x from he a ha,← ContinuousLinearMap.mul_apply,(hy a ha).eq]
  rfl

/-- The tail limit needs cyclicity and the mirror identities only. -/
theorem mirror_tail_limit [DecidableEq G] (W : G → VonNeumannAlgebra H)
    (M : VonNeumannAlgebra H) (Ω : H)
    (hm : M ≤ (sitesJoin W Set.univ).commutant)
    (hc : ∀ i j, i ≠ j → W i ≤ (W j).commutant)
    (hd : DenseRange (fun a : ((M ⊔ sitesJoin W Set.univ).commutant ⊔
      sitesJoin W Set.univ).toStarSubalgebra => a.val Ω))
    (S : Finset G → Set A) (hs : Antitone S)
    (hx : ∀ a, X a ∈ M)
    (hy : ∀ K a, a ∈ S K → Y a ∈ sitesJoin W (↑K : Set G)ᶜ)
    (he : ∀ a, X a Ω = Y a Ω) :
    ∀ x, Tendsto (fun K => mirrorProjection X Y (S K) x) atTop (𝓝 x) := by
  apply cyclic_subspaces Ω W _ hd (fun K => mirrorSpace X Y (S K))
  · exact fun _ _ h _ hv a ha => hv a (hs h ha)
  · exact fun _ a _ => he a
  · intro b hb K
    apply mirror_invariant
    · exact fun a _ => (mem_commutant_iff.mp hb _ ((show M ≤ M ⊔ sitesJoin W Set.univ from le_sup_left) (hx a))).symm
    · intro a ha
      have hY := sitesJoin_mono W (Set.subset_univ _) (hy K a ha)
      exact (mem_commutant_iff.mp hb _
        ((show sitesJoin W Set.univ ≤ M ⊔ sitesJoin W Set.univ from le_sup_right) hY)).symm
  · intro i b hb K hi
    apply mirror_invariant
    · exact fun a _ => mem_commutant_iff.mp (hm (hx a)) _
        ((sitesJoin_le W).mp le_rfl i (Set.mem_univ _) hb)
    · intro a ha
      have hl : sitesJoin W (↑K : Set G)ᶜ ≤ (W i).commutant :=
        (sitesJoin_le W).mpr fun j hj => hc j i (fun e => hj (e.symm ▸ hi))
      exact mem_commutant_iff.mp (hl (hy K a ha)) b hb

end
end Entropy
