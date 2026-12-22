import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! Generating channels in the sense of Definition 3.1. -/
namespace Entropy
open Filter Topology
open scoped CStarAlgebra
noncomputable section

structure AlgebraData where
  carrier : Type
  [algebra : CStarAlgebra carrier]
  [order : PartialOrder carrier]
  [starOrder : StarOrderedRing carrier]

attribute [instance] AlgebraData.algebra AlgebraData.order AlgebraData.starOrder
instance : CoeSort AlgebraData Type := ⟨AlgebraData.carrier⟩

structure Block extends AlgebraData where
  [finite : FiniteDimensional ℂ carrier]

attribute [instance] Block.finite
instance : CoeSort Block Type := ⟨fun B => B.carrier⟩

structure Channel (A B : AlgebraData) where
  cp : A →CP B
  unital : cp 1 = 1

variable {A B C : AlgebraData}

instance : CoeFun (Channel A B) (fun _ => A → B) := ⟨fun f => f.cp⟩

def Channel.comp (g : Channel B C) (f : Channel A B) : Channel A C where
  cp := {
    toLinearMap := g.cp.toLinearMap.comp f.cp.toLinearMap
    map_cstarMatrix_nonneg' := fun k M h =>
      g.cp.map_cstarMatrix_nonneg' k _ (f.cp.map_cstarMatrix_nonneg' k M h) }
  unital := by
    change g.cp (f.cp 1) = 1
    rw [f.unital,g.unital]

theorem channel_comp_apply (g : Channel B C) (f : Channel A B) (x : A) :
    (g.comp f) x = g (f x) := rfl

def homChannel (φ : A →⋆ₐ[ℂ] B) : Channel A B where
  cp := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap φ
  unital := map_one φ

/-- A concrete presentation of the tensor product by commuting site copies.
The dimension condition excludes quotients of the finite tensor products. -/
structure TensorSystem (G : Type) [Group G] (T : AlgebraData) where
  base : Block
  site : G → (base →⋆ₐ[ℂ] T)
  faithful : ∀ g, Function.Injective (site g)
  commute : ∀ g h, g ≠ h → ∀ x y, Commute (site g x) (site h y)
  block : Finset G → Block
  incl : ∀ U, (block U →⋆ₐ[ℂ] T)
  embeds : ∀ U, Function.Injective (incl U)
  generated : ∀ U, (incl U).range =
    StarAlgebra.adjoin ℂ (⋃ g ∈ U, Set.range (site g))
  dimension : ∀ U, Module.finrank ℂ (block U) = Module.finrank ℂ base ^ U.card
  dense : Dense (⋃ U, Set.range (incl U))
  shift : G →* (T ≃⋆ₐ[ℂ] T)
  shifted : ∀ g h x, shift g (site h x) = site (g * h) x

variable {G : Type} [Group G] {T M : AlgebraData}

theorem block_inclusion (S : TensorSystem G T) {U V : Finset G} (h : U ⊆ V) :
    (S.incl U).range ≤ (S.incl V).range := by
  rw [S.generated,S.generated]
  exact StarAlgebra.adjoin_mono (Set.iUnion₂_mono' fun g hg => ⟨g,h hg,Set.Subset.rfl⟩)

def restrictChannel (S : TensorSystem G T) (φ : Channel T M) (U : Finset G) :
    Channel (S.block U).toAlgebraData M :=
  φ.comp (homChannel (S.incl U))

def Factor (S : TensorSystem G T) (D : Block) :=
  Σ U : Finset G, Channel D.toAlgebraData (S.block U).toAlgebraData

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [hc : CompleteSpace X]

def evaluateUW (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) {D : Block}
    (u : Channel D.toAlgebraData M) (x : D) (w : X) := e.symm (u x) w

def localUW (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (S : TensorSystem G T)
    (φ : Channel T M) (D : Block) (p : Factor S D) : D → X → ℂ :=
  evaluateUW (D := D) e ((restrictChannel S φ p.1).comp p.2)

def Generating (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (S : TensorSystem G T)
    (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M) : Prop :=
  CompleteSpace X ∧
  (∀ g x, φ (S.shift g x) = α g (φ x)) ∧
  ∀ (D : Block) (u : Channel D.toAlgebraData M),
    evaluateUW (D := D) e u ∈ closure (Set.range (localUW e S φ D))

/-- Finite families of neighborhoods, ordered by inclusion, index a single net. -/
theorem closure_range_net {Y Z : Type} [TopologicalSpace Z] (p : Y → Z) (z : Z) :
    z ∈ closure (Set.range p) ↔
      ∃ (I : Type) (_ : SemilatticeSup I) (_ : Nonempty I) (q : I → Y),
        Tendsto (fun i => p (q i)) atTop (𝓝 z) := by
  classical
  constructor
  · intro h
    let N := {s : Set Z // s ∈ 𝓝 z}
    have ex (S : Finset N) : ∃ y, ∀ s ∈ S, p y ∈ s.val := by
      have ht : (⋂ s ∈ S, s.val) ∈ 𝓝 z :=
        (biInter_mem S.finite_toSet).mpr fun s _ => s.property
      obtain ⟨x,hx,y,rfl⟩ := mem_closure_iff_nhds.mp h _ ht
      exact ⟨y,Set.mem_iInter₂.mp hx⟩
    choose q hq using ex
    refine ⟨Finset N,inferInstance,inferInstance,q,?_⟩
    rw [tendsto_def]
    intro s hs
    let t : N := ⟨s,hs⟩
    filter_upwards [eventually_ge_atTop ({t} : Finset N)] with S hS
    exact hq S t (hS (Finset.mem_singleton_self _))
  · rintro ⟨I,ord,ne,q,hq⟩
    exact mem_closure_of_tendsto hq (Eventually.of_forall fun i => ⟨q i,rfl⟩)

include hc
/-- Definition 3.1 in the directed-net formulation of the manuscript. -/
theorem generating_iff_net (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (S : TensorSystem G T)
    (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M) :
    Generating e S α φ ↔
      (∀ g x, φ (S.shift g x) = α g (φ x)) ∧
      ∀ (D : Block) (u : Channel D.toAlgebraData M),
        ∃ (I : Type) (_ : SemilatticeSup I) (_ : Nonempty I) (p : I → Factor S D),
          ∀ (x : D) (w : X), Tendsto
            (fun i => e.symm (φ (S.incl (p i).1 ((p i).2 x))) w) atTop
            (𝓝 (e.symm (u x) w)) := by
  unfold Generating
  rw [and_iff_right hc]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro D
  apply forall_congr'
  intro u
  rw [closure_range_net]
  apply exists_congr
  intro I
  apply exists_congr
  intro ord
  apply exists_congr
  intro ne
  apply exists_congr
  intro p
  rw [tendsto_pi_nhds]
  exact forall_congr' fun x => tendsto_pi_nhds

/-- Local channels approximating the identity suffice for all finite tests. -/
theorem generating_of_approximation (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M) (S : TensorSystem G T)
    (α : G →* (M ≃⋆ₐ[ℂ] M)) (φ : Channel T M)
    (he : ∀ g x, φ (S.shift g x) = α g (φ x))
    (E : ∀ U, Channel M (S.block U).toAlgebraData)
    (h : ∀ x w, Tendsto (fun U => e.symm (φ (S.incl U (E U x))) w)
      atTop (𝓝 (e.symm x w))) : Generating e S α φ := by
  classical
  rw [generating_iff_net]
  refine ⟨he,fun D u => ⟨Finset G,inferInstance,inferInstance,
    fun U => ⟨U,(E U).comp u⟩,?_⟩⟩
  exact fun x w => h (u x) w

end
end Entropy
