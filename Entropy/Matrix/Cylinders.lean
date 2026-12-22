import Entropy.Matrix.Pull
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace Entropy
open Finset
noncomputable section
variable {G K : Type} [Fintype K] [TopologicalSpace K] [DiscreteTopology K]

def functionBlock (I : Type) [Fintype I] : Block where
  carrier := I → ℂ
  algebra := inferInstance
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _
  finite := inferInstance

def shiftAlgebra (G K : Type) [Fintype K] [TopologicalSpace K] [DiscreteTopology K] :
    AlgebraData where
  carrier := C(G → K,ℂ)
  algebra := inferInstance
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

def coordinate (g : G) : (K → ℂ) →⋆ₐ[ℂ] C(G → K,ℂ) where
  toFun x := ⟨fun w => x (w g),(continuous_of_discreteTopology (f := x)).comp (continuous_apply g)⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def cylinder (A : Finset G) : (Config A K → ℂ) →⋆ₐ[ℂ] C(G → K,ℂ) where
  toFun x := ⟨fun w => x (fun g => w g),
    (continuous_of_discreteTopology (f := x)).comp (continuous_pi fun g => continuous_apply g.val)⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl
  map_star' _ := rfl

omit [Fintype K] in
theorem cylinder_injective [Nonempty K] (A : Finset G) :
    Function.Injective (cylinder (K := K) A) := by
  classical
  intro f g h
  funext x
  let w : G → K := fun i => if hi : i ∈ A then x ⟨i,hi⟩ else Classical.arbitrary K
  have he : (fun i : A => w i) = x := by funext i; simp [w,i.property]
  have e : f (fun i : A => w i) = g (fun i : A => w i) :=
    DFunLike.congr_fun h w
  rwa [he] at e

theorem coordinate_in_range (A : Finset G) (g : G) (hg : g ∈ A) (x : K → ℂ) :
    coordinate g x ∈ (cylinder (K := K) A).range :=
  ⟨fun w => x (w ⟨g,hg⟩),rfl⟩

theorem cylinder_range (A : Finset G) :
    (cylinder (K := K) A).range =
      StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (coordinate (K := K) g)) := by
  classical
  let D := StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (coordinate (K := K) g))
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    let q := fun (u : Config A K) (g : A) =>
      coordinate (G := G) g.val (fun i : K => if u g = i then (1 : ℂ) else 0)
    have he : cylinder A x = ∑ u : Config A K, x u • ∏ g : A, q u g := by
      ext w
      rw [ContinuousMap.sum_apply,sum_eq_single (fun g : A => w g)]
      · simp [q,coordinate,cylinder]
      · intro u _ hu
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
        rw [ContinuousMap.smul_apply,ContinuousMap.prod_apply,prod_eq_zero (mem_univ i),smul_zero]
        exact if_neg hi
      · simp
    change cylinder A x ∈ D
    rw [he]
    apply D.toSubalgebra.sum_mem
    intro u _
    apply D.toSubalgebra.smul_mem
    apply D.toSubalgebra.prod_mem
    intro i _
    apply StarAlgebra.mem_adjoin_of_mem
    exact Set.mem_iUnion₂.mpr ⟨i.val,i.property,_,rfl⟩
  · apply StarAlgebra.adjoin_le
    intro x hx
    obtain ⟨g,hg,f,rfl⟩ := Set.mem_iUnion₂.mp hx
    exact coordinate_in_range A g hg f

theorem cylinders_dense : Dense (⋃ A : Finset G, Set.range (cylinder (K := K) A)) := by
  classical
  let D := fun A : Finset G => (cylinder (K := K) A).range
  have mono : Monotone D := by
    intro A B h
    unfold D
    rw [cylinder_range,cylinder_range]
    exact StarAlgebra.adjoin_mono (Set.iUnion₂_mono' fun g hg => ⟨g,h hg,Set.Subset.rfl⟩)
  have hs : (⨆ A, D A).SeparatesPoints := by
    intro x y h
    obtain ⟨g,hg⟩ := Function.ne_iff.mp h
    let f := fun k : K => if x g = k then (1 : ℂ) else 0
    have hm : coordinate g f ∈ D {g} := coordinate_in_range _ _ (by simp) f
    refine ⟨_,⟨coordinate g f,(le_iSup D {g}) hm,rfl⟩,?_⟩
    change f (x g) ≠ f (y g)
    simp [f,hg]
  have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs
  change Dense (⋃ A, ↑(D A) : Set C(G → K,ℂ))
  rw [← StarSubalgebra.coe_iSup_of_directed mono.directed_le]
  intro x
  change x ∈ (iSup D).topologicalClosure
  rw [ht]
  trivial

variable [Group G]

def rotateLabels (g : G) (x : C(G → K,ℂ)) : C(G → K,ℂ) :=
  ⟨fun w => x (fun i => w (g*i)),x.continuous.comp (continuous_pi fun i => continuous_apply (g*i))⟩

def rotateEquiv (g : G) : C(G → K,ℂ) ≃⋆ₐ[ℂ] C(G → K,ℂ) where
  toFun := rotateLabels g
  invFun := rotateLabels g⁻¹
  left_inv x := by ext w; simp [rotateLabels]
  right_inv x := by ext w; simp [rotateLabels]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

def rotateAction : G →* (C(G → K,ℂ) ≃⋆ₐ[ℂ] C(G → K,ℂ)) where
  toFun := rotateEquiv
  map_one' := by
    apply DFunLike.ext
    intro x
    change rotateLabels 1 x = x
    ext w
    simp [rotateLabels]
  map_mul' := by
    intro g h
    apply DFunLike.ext
    intro x
    change rotateLabels (g*h) x = rotateLabels g (rotateLabels h x)
    ext w
    simp [rotateLabels,mul_assoc]

def classicalSystem (G K : Type) [Group G] [DecidableEq G] [Fintype K] [Nonempty K]
    [TopologicalSpace K] [DiscreteTopology K] : TensorSystem G (shiftAlgebra G K) where
  base := functionBlock K
  site := coordinate
  faithful g := by
    intro x y h
    funext i
    exact DFunLike.congr_fun (show coordinate g x = coordinate g y from h) (fun _ => i)
  commute g h _ x y := mul_comm (coordinate g x) (coordinate h y)
  block A := functionBlock (Config A K)
  incl := cylinder
  embeds := cylinder_injective
  generated := cylinder_range
  dimension A := by
    change Module.finrank ℂ (Config A K → ℂ) = Module.finrank ℂ (K → ℂ) ^ A.card
    simp [Config]
  dense := cylinders_dense
  shift := rotateAction
  shifted _ _ _ := rfl

end
end Entropy
