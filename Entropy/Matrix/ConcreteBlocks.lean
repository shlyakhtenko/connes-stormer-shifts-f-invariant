import Entropy.Matrix.FullCoordinates

namespace Entropy
open Matrix Finset
noncomputable section
variable {G I : Type} [DecidableEq G] [DecidableEq I] [Fintype I] [Nonempty I]
  {T : AlgebraData} (site : G → (Matrix I I ℂ →⋆ₐ[ℂ] T))
  (hc : ∀ g h, g ≠ h → ∀ x y, Commute (site g x) (site h y))

def concreteUnits : SiteUnits G I T where
  unit g i j := site g (single i j 1)
  comm g h hn _ _ _ _ := hc g h hn _ _

theorem concrete_block (A : Finset G) :
    ∃ f : Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T, ∀ i j,
      f (single i j 1) = tensorWord (concreteUnits site hc) i j := by
  obtain ⟨v,hv⟩ := tensor_channel_exists (B := fullMatrix I) site hc (matrixIdentity I) A
  change ∀ i j, v (single i j 1) = tensorWord (concreteUnits site hc) i j at hv
  refine ⟨homOfUnits v ?_,hv⟩
  intro i j k l
  rw [hv,hv,hv]
  apply word_multiply
  intro g a b c d
  simp only [concreteUnits,← map_mul]
  by_cases h : b = c
  · subst c
    rw [single_mul_single_same,one_mul,if_pos rfl]
  · rw [single_mul_single_of_ne (1 : ℂ) a b c h,map_zero,if_neg h]

omit [Nonempty I] in
theorem matrix_range_test {J : Type} [Fintype J] [DecidableEq J]
    (f : Matrix J J ℂ →⋆ₐ[ℂ] T) (B : StarSubalgebra ℂ T)
    (h : ∀ i j, f (single i j 1) ∈ B) : f.range ≤ B := by
  rintro _ ⟨x,rfl⟩
  induction x using Matrix.induction_on' with
  | h_zero => simp
  | h_add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  | h_std_basis i j z =>
    have he := B.smul_mem (h i j) z
    rwa [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] at he

omit [Nonempty I] in
theorem concrete_range (A : Finset G) (f : Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hf : ∀ i j, f (single i j 1) = tensorWord (concreteUnits site hc) i j) :
    f.range = StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (site g)) := by
  let s := concreteUnits site hc
  let B := StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (site g))
  apply le_antisymm
  · apply matrix_range_test
    intro i j
    rw [hf]
    suffices ∀ C : Finset G, C ⊆ A → ∀ x y : Config C I, tensorWord s x y ∈ B from
      this A (by exact subset_rfl) i j
    intro C
    induction C using Finset.induction_on with
    | empty => intros; simp [tensorWord]
    | @insert g C hg ih =>
      intro h x y
      obtain ⟨x,rfl⟩ := (insertConfig hg).surjective x
      obtain ⟨y,rfl⟩ := (insertConfig hg).surjective y
      rw [word_insert]
      apply B.mul_mem _ (ih (subset_trans (subset_insert _ _) h) _ _)
      unfold B
      apply StarAlgebra.mem_adjoin_of_mem
      exact Set.mem_iUnion₂.mpr ⟨g,h (mem_insert_self _ _),single x.1 y.1 1,rfl⟩
  · apply StarAlgebra.adjoin_le
    refine Set.iUnion₂_subset fun g hg => ?_
    change (site g).range ≤ f.range
    apply matrix_range_test
    intro i j
    have ht (a : G) : ∑ k, s.unit a k k = 1 := by
      change ∑ k, site a (single k k 1) = 1
      rw [← map_sum,sum_single_one,map_one]
    let C := A.erase g
    have hd : Disjoint ({g} : Finset G) C := disjoint_singleton_left.mpr (notMem_erase _ _)
    have he : {g} ∪ C = A := by rw [singleton_union,insert_erase hg]
    let e := mergeConfig (F := I) hd he
    refine ⟨∑ k : Config C I, single (e (fun _ => i,k)) (e (fun _ => j,k)) 1,?_⟩
    rw [map_sum]
    have hsum (k : Config C I) :
        f (single (e (fun _ => i,k)) (e (fun _ => j,k)) 1) =
          site g (single i j 1) * tensorWord s k k := by
      rw [hf]
      refine (word_split s hd he (fun _ => i) (fun _ => j) k k).trans ?_
      congr 1
      simp [tensorWord,wordEntry,s,concreteUnits]
    exact (sum_congr rfl (fun k _ => hsum k)).trans (by
      rw [← Finset.mul_sum,word_normalized s ht,mul_one])

omit [Nonempty I] [DecidableEq G] in
theorem site_adjoin_union :
    (StarAlgebra.adjoin ℂ (⋃ g, Set.range (site g)) : Set T) =
      ⋃ A : Finset G, (StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (site g)) : Set T) := by
  classical
  let B := fun A : Finset G => StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (site g))
  have mono : Monotone B := fun _ _ h => StarAlgebra.adjoin_mono
    (Set.iUnion₂_mono' fun g hg => ⟨g,h hg,Set.Subset.rfl⟩)
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    change x ∈ StarAlgebra.adjoin ℂ (⋃ g, Set.range (site g)) at hx
    change ∃ A, x ∈ B A
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
      refine ⟨{g},?_⟩
      unfold B
      apply StarAlgebra.mem_adjoin_of_mem
      exact Set.mem_iUnion₂.mpr ⟨g,mem_singleton_self _,hg⟩
    | algebraMap z => exact ⟨∅,(B ∅).algebraMap_mem z⟩
    | add x y _ _ hx hy =>
      obtain ⟨A,ha⟩ := hx
      obtain ⟨C,hc'⟩ := hy
      exact ⟨A ∪ C,(B _).add_mem (mono subset_union_left ha) (mono subset_union_right hc')⟩
    | mul x y _ _ hx hy =>
      obtain ⟨A,ha⟩ := hx
      obtain ⟨C,hc'⟩ := hy
      exact ⟨A ∪ C,(B _).mul_mem (mono subset_union_left ha) (mono subset_union_right hc')⟩
    | star x _ hx =>
      obtain ⟨A,ha⟩ := hx
      exact ⟨A,(B A).star_mem' ha⟩
  · rintro ⟨A,ha⟩
    exact StarAlgebra.adjoin_mono (R := ℂ)
      (Set.iUnion₂_subset fun g _ => Set.subset_iUnion (fun i => Set.range (site i)) g) ha

variable [Group G] [Nontrivial T]

include hc in
theorem concrete_tensor_system
    (σ : G →* (T ≃⋆ₐ[ℂ] T)) (hσ : ∀ g h x, σ g (site h x) = site (g*h) x)
    (hd : Dense (StarAlgebra.adjoin ℂ (⋃ g, Set.range (site g)) : Set T)) :
    ∃ S : TensorSystem G T, S.shift = σ ∧
      (∃ b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base, ∀ g x, S.site g (b x) = site g x) ∧
      ∀ A, (S.incl A).range = StarAlgebra.adjoin ℂ (⋃ g ∈ A, Set.range (site g)) := by
  choose f hf using concrete_block site hc
  have hr := fun A => concrete_range site hc A (f A) (hf A)
  let S : TensorSystem G T := {
    base := matrixBlock I
    site := site
    faithful := fun g => RingHom.injective (site g).toRingHom
    commute := hc
    block := fun A => matrixBlock (Config A I)
    incl := f
    embeds := fun A => RingHom.injective (f A).toRingHom
    generated := hr
    dimension := by
      intro A
      change Module.finrank ℂ (Matrix (Config A I) (Config A I) ℂ) =
        Module.finrank ℂ (Matrix I I ℂ) ^ A.card
      rw [Module.finrank_matrix,Module.finrank_matrix]
      simp [Config,mul_pow]
    dense := by
      change Dense (⋃ A, ((f A).range : Set T))
      simp_rw [hr]
      rwa [← site_adjoin_union]
    shift := σ
    shifted := hσ }
  exact ⟨S,rfl,⟨StarAlgEquiv.refl,fun _ _ => rfl⟩,hr⟩

end
end Entropy
