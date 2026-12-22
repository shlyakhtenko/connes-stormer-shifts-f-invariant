import Entropy.Matrix.CenterExhaustion

namespace Entropy
open VonNeumannAlgebra
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
  {A B C D : VonNeumannAlgebra H}

def vnPull (N : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  toStarSubalgebra := N.toStarSubalgebra.comap (StarAlgHomClass.toStarAlgHom (R := ℂ) e)
  centralizer_centralizer' := by
    refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
    intro a ha
    change e a ∈ N
    rw [← commutant_commutant N,mem_commutant_iff]
    intro b hb
    have h : e.symm b ∈ Set.centralizer
        ((N.toStarSubalgebra.comap (StarAlgHomClass.toStarAlgHom (R := ℂ) e)) : Set (H →L[ℂ] H)) := by
      intro x hx
      change e x ∈ N at hx
      apply (show Function.Injective e from e.injective)
      rw [map_mul,map_mul,e.apply_symm_apply]
      exact mem_commutant_iff.mp hb _ hx
    simpa only [map_mul,StarAlgEquiv.apply_symm_apply] using congrArg e (ha _ h)

def carriesVN (A B : VonNeumannAlgebra H) := ∀ a, a ∈ A ↔ e a ∈ B

variable {e}

theorem carriesVN.reverse (h : carriesVN e A B) : carriesVN e.symm B A :=
  fun b => by simpa only [StarAlgEquiv.apply_symm_apply] using (h (e.symm b)).symm

theorem carriesVN.join (h : carriesVN e A B) (k : carriesVN e C D) :
    carriesVN e (A ⊔ C) (B ⊔ D) := by
  have hf : A ⊔ C ≤ vnPull e (B ⊔ D) :=
    sup_le (fun x hx => (show B ≤ B ⊔ D from le_sup_left) ((h x).mp hx))
      (fun x hx => (show D ≤ B ⊔ D from le_sup_right) ((k x).mp hx))
  have hr : B ⊔ D ≤ vnPull e.symm (A ⊔ C) :=
    sup_le (fun x hx => (show A ≤ A ⊔ C from le_sup_left) ((h.reverse x).mp hx))
      (fun x hx => (show C ≤ A ⊔ C from le_sup_right) ((k.reverse x).mp hx))
  exact fun x => ⟨fun hx => hf hx,fun hx => (e.symm_apply_apply x) ▸
    (show e.symm (e x) ∈ A ⊔ C from hr hx)⟩

theorem carriesVN.commutant (h : carriesVN e A B) :
    carriesVN e A.commutant B.commutant := by
  intro a
  rw [mem_commutant_iff,mem_commutant_iff]
  constructor
  · intro ha b hb
    obtain ⟨x,rfl⟩ := e.surjective b
    simpa only [map_mul] using congrArg e (ha x ((h x).mpr hb))
  · intro ha x hx
    apply e.injective
    rw [map_mul,map_mul]
    exact ha _ ((h x).mp hx)

theorem carriesVN.center (h : carriesVN e A B) :
    carriesVN e (vnCenter A) (vnCenter B) := by
  rw [(center_pair A).1,(center_pair B).1]
  exact (h.commutant.join h).commutant

theorem carries_sites {G : Type} (W : G → VonNeumannAlgebra H)
    (σ : G ≃ G) (h : ∀ i, carriesVN e (W i) (W (σ i))) {U V : Set G}
    (hu : σ '' U = V) : carriesVN e (sitesJoin W U) (sitesJoin W V) := by
  subst V
  have hf : sitesJoin W U ≤ vnPull e (sitesJoin W (σ '' U)) :=
    (sitesJoin_le W).mpr fun i hi x hx =>
      (sitesJoin_le W).mp (le_refl (sitesJoin W (σ '' U))) _ ⟨i,hi,rfl⟩ ((h i x).mp hx)
  have hr : sitesJoin W (σ '' U) ≤ vnPull e.symm (sitesJoin W U) := by
    apply (sitesJoin_le W).mpr
    rintro _ ⟨i,hi,rfl⟩ x hx
    exact (sitesJoin_le W).mp (le_refl (sitesJoin W U)) i hi (((h i).reverse x).mp hx)
  exact fun x => ⟨fun hx => hf hx,fun hx => (e.symm_apply_apply x) ▸
    (show e.symm (e x) ∈ sitesJoin W U from hr hx)⟩

end
end Entropy
