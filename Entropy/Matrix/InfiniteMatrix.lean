import Entropy.Matrix.WaveShift
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

namespace Entropy
noncomputable section
variable {G I : Type} [DecidableEq I] [Fintype I] {T : AlgebraData}
  (site : G → (Matrix I I ℂ →⋆ₐ[ℂ] T))

def siteClosure := (StarAlgebra.adjoin ℂ (⋃ g, Set.range (site g))).topologicalClosure

instance closureComplete : CompleteSpace (siteClosure site) := by
  unfold siteClosure
  infer_instance

instance closureCStar : CStarAlgebra (siteClosure site) where

def closureData : AlgebraData where
  carrier := siteClosure site
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

def innerSite (g : G) : Matrix I I ℂ →⋆ₐ[ℂ] siteClosure site :=
  (site g).codRestrict _ (fun x => by
    apply StarSubalgebra.le_topologicalClosure
    apply StarAlgebra.mem_adjoin_of_mem
    exact Set.mem_iUnion.mpr ⟨g,x,rfl⟩)

theorem innerSite_dense :
    Dense (StarAlgebra.adjoin ℂ (⋃ g, Set.range (innerSite site g)) : Set (siteClosure site)) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  let f := (siteClosure site).subtype
  have he : f '' (⋃ g, Set.range (innerSite site g)) = ⋃ g, Set.range (site g) := by
    rw [Set.image_iUnion]
    apply congrArg Set.iUnion
    funext g
    rw [← Set.range_comp]
    rfl
  change (x : T) ∈ closure (((StarAlgebra.adjoin ℂ (⋃ g, Set.range (innerSite site g))).map f) : Set T)
  rw [StarAlgHom.map_adjoin,he]
  exact x.property

variable [Group G] (σ : G →* (T ≃⋆ₐ[ℂ] T))
  (hσ : ∀ g h x, σ g (site h x) = site (g*h) x)

include hσ in
theorem shift_closed (g : G) (x : siteClosure site) : σ g x.val ∈ siteClosure site := by
  let B := StarAlgebra.adjoin ℂ (⋃ g, Set.range (site g))
  have h : Set.MapsTo (σ g) (B : Set T) (B : Set T) := by
    intro y hy
    change y ∈ StarAlgebra.adjoin ℂ (⋃ g, Set.range (site g)) at hy
    change σ g y ∈ B
    induction hy using StarAlgebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨k,w,rfl⟩ := Set.mem_iUnion.mp hz
      rw [hσ]
      unfold B
      apply StarAlgebra.mem_adjoin_of_mem
      exact Set.mem_iUnion.mpr ⟨g*k,w,rfl⟩
    | algebraMap z => rw [AlgHomClass.commutes]; exact B.algebraMap_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact B.add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact B.mul_mem ha hb
    | star _ _ ha => rw [map_star]; exact B.star_mem' ha
  exact h.closure (show Continuous (σ g) by fun_prop) x.property
def innerShift (g : G) : siteClosure site ≃⋆ₐ[ℂ] siteClosure site where
  toFun x := ⟨σ g x.val,shift_closed site σ hσ g x⟩
  invFun x := ⟨σ g⁻¹ x.val,shift_closed site σ hσ g⁻¹ x⟩
  left_inv x := Subtype.ext (by
    change σ g⁻¹ (σ g x.val) = x.val
    rw [map_inv]; exact (σ g).symm_apply_apply _)
  right_inv x := Subtype.ext (by
    change σ g (σ g⁻¹ x.val) = x.val
    rw [map_inv]; exact (σ g).apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add (σ g) x.val y.val)
  map_mul' x y := Subtype.ext (map_mul (σ g) x.val y.val)
  map_smul' z x := Subtype.ext (map_smul (σ g) z x.val)
  map_star' x := Subtype.ext (map_star (σ g) x.val)

def innerAction : G →* (siteClosure site ≃⋆ₐ[ℂ] siteClosure site) where
  toFun := innerShift site σ hσ
  map_one' := by
    apply StarAlgEquiv.ext
    intro x
    apply Subtype.ext
    change σ 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply StarAlgEquiv.ext
    intro x
    apply Subtype.ext
    change σ (g*h) x.val = σ g (σ h x.val)
    rw [map_mul]; rfl

variable [DecidableEq G] [Nonempty I] [Nontrivial T]

include hσ in
theorem generated_tensor_system
    (hc : ∀ g h, g ≠ h → ∀ x y, Commute (site g x) (site h y)) :
    ∃ S : TensorSystem G (closureData site), S.shift = innerAction site σ hσ ∧
      (∃ b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base, ∀ g x, S.site g (b x) = innerSite site g x) ∧
      ∀ A, (S.incl A).range = StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (innerSite site g)) := by
  letI : Nontrivial (closureData site).carrier :=
    ⟨⟨0,1,fun h => zero_ne_one (congrArg (fun x : siteClosure site => x.val) h : (0 : T) = 1)⟩⟩
  apply concrete_tensor_system (T := closureData site) (innerSite site) _
    (innerAction site σ hσ) _ (innerSite_dense site)
  · intro g h hne x y
    exact Subtype.ext (hc g h hne x y).eq
  · intro g h x
    exact Subtype.ext (hσ g h x)

end
end Entropy
namespace Entropy
noncomputable section
variable (G I : Type) [Group G] [DecidableEq G] [Fintype I] [DecidableEq I] [Nonempty I]

def infiniteMatrixAlgebra : AlgebraData :=
  closureData (T := waveAlgebra (G → I)) (waveSite (G := G) (I := I))

theorem infinite_matrix_shift :
    ∃ S : TensorSystem G (infiniteMatrixAlgebra G I),
      (∃ b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base, ∀ g x,
        (S.site g (b x) : siteClosure (T := waveAlgebra (G → I)) waveSite).val = waveSite g x) ∧
      ∀ g x, (S.shift g x : siteClosure (T := waveAlgebra (G → I)) waveSite).val =
        waveAction G I g (x : siteClosure (T := waveAlgebra (G → I)) waveSite).val := by
  classical
  let x : G → I := fun _ => Classical.arbitrary I
  let v : Wave (G → I) := lp.single 2 x (1 : ℂ)
  letI : Nontrivial (Wave (G → I)) := ⟨⟨v,0,fun h => by
    have e := congrArg (fun w : Wave (G → I) => w x) h
    change lp.single (E := fun _ : G → I => ℂ) 2 x 1 x = (0 : ℂ) at e
    rw [lp.single_apply_self] at e
    exact one_ne_zero e⟩⟩
  letI : Nontrivial (waveAlgebra (G → I)).carrier :=
    inferInstanceAs (Nontrivial (Wave (G → I) →L[ℂ] Wave (G → I)))
  obtain ⟨S,hS,⟨b,hb⟩,_⟩ := generated_tensor_system (T := waveAlgebra (G → I))
    waveSite (waveAction G I) wave_covariant wave_sites_commute
  refine ⟨S,⟨b,?_⟩,?_⟩
  · intro g x
    exact congrArg (fun y : siteClosure (T := waveAlgebra (G → I)) waveSite => y.val) (hb g x)
  · intro g x
    rw [hS]; rfl
end
end Entropy
