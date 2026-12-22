import Entropy.Matrix.Labels

namespace Entropy
open Matrix Finset
noncomputable section
variable {G F α : Type} [Group G] [DecidableEq G] [Fintype F] [DecidableEq F]
  {T : AlgebraData} (S : TensorSystem G T)
  (u : Channel (fullMatrix F) S.base.toAlgebraData) {U : Finset G}
  (v : Channel (fullMatrix (Config U F)) (S.block U).toAlgebraData)
  (hv : ∀ i j, S.incl U (v (single i j 1)) =
    tensorWord (localUnits S.site S.commute u) i j)

include hv in
theorem site_single_lift (g : G) (hg : g ∈ U) (i j : F) :
    ∃ X, S.incl U (v X) = S.site g (u (single i j 1)) := by
  let m := localUnits S.site S.commute u
  have hu (a : G) : ∑ i, m.unit a i i = 1 := by
    change ∑ i, S.site a (u (single i i 1)) = 1
    rw [← map_sum,← map_sum,Matrix.sum_single_one,u.unital,map_one]
  have h : Disjoint {g} (U.erase g) := by simp
  have e : {g} ∪ U.erase g = U := by simp [hg]
  let a (k : F) (x : Config (U.erase g) F) :=
    mergeConfig h e ((fun _ => k),x)
  refine ⟨∑ x, single (a i x) (a j x) (1 : ℂ),?_⟩
  rw [map_sum,map_sum]
  simp_rw [hv]
  change ∑ x, tensorWord m (a i x) (a j x) = m.unit g i j
  have ht : tensorWord m (A := {g}) (fun _ => i) (fun _ => j) = m.unit g i j := by
    simp [tensorWord,wordEntry]
  simp only [a,word_split,ht,← Finset.mul_sum,word_normalized m hu,mul_one]

include hv in
theorem site_lift (g : G) (hg : g ∈ U) (Y : Matrix F F ℂ) :
    ∃ X, S.incl U (v X) = S.site g (u Y) := by
  induction Y using Matrix.induction_on' with
  | h_zero => exact ⟨0,by simp⟩
  | h_add A B ha hb =>
    obtain ⟨X,hX⟩ := ha
    obtain ⟨Z,hZ⟩ := hb
    exact ⟨X+Z,by rw [map_add,map_add,hX,hZ,map_add,map_add]⟩
  | h_std_basis i j z =>
    obtain ⟨X,hX⟩ := site_single_lift S u v hv g hg i j
    refine ⟨z • X,?_⟩
    rw [map_smul,map_smul,hX,← map_smul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

variable [DecidableEq α] (r : F → α)

include hv in
theorem block_surjective (h : HasBlocks r u) (hs : Function.Surjective u) :
    Function.Surjective v := by
  have law := block_word_law r S u h v hv
  intro y
  have hy : S.incl U y ∈ StarAlgebra.adjoin ℂ (⋃ g ∈ U, Set.range (S.site g)) := by
    rw [← S.generated]
    exact ⟨y,rfl⟩
  suffices e : ∃ X, S.incl U (v X) = S.incl U y by
    obtain ⟨X,hX⟩ := e
    exact ⟨X,S.embeds U hX⟩
  generalize S.incl U y = z at hy ⊢
  induction hy using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g,hg,a,rfl⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨Y,rfl⟩ := hs a
    exact site_lift S u v hv g hg Y
  | algebraMap z =>
    exact ⟨z • (1 : Matrix (Config U F) (Config U F) ℂ),by
      rw [map_smul,v.unital,map_smul,map_one,Algebra.algebraMap_eq_smul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨X,rfl⟩ := hx
    obtain ⟨Y,rfl⟩ := hy
    exact ⟨X+Y,by rw [map_add,map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨X,rfl⟩ := hx
    obtain ⟨Y,rfl⟩ := hy
    exact ⟨pinch (labels r) X * Y,by rw [pinch_multiply _ _ law,map_mul]⟩
  | star x _ hx =>
    obtain ⟨X,rfl⟩ := hx
    exact ⟨star X,by rw [channel_star,map_star]⟩

include r in
theorem projected_chart [Nonempty F] (h : HasBlocks r u) (hs : Function.Surjective u)
    (hd : Fintype.card (PairsOf r) = Module.finrank ℂ S.base)
    {M : AlgebraData} (φ : Channel T M) (α' : G →* (M ≃⋆ₐ[ℂ] M))
    (he : ∀ g x, φ (S.shift g x) = α' g (φ x)) :
    ∃ (q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A F))
      (w : ChannelFamily M (fun A : Finset G => Config A F)),
      (∀ A, w.ch A = projectedRestriction S q φ A) ∧
      ∀ g, Translates w (Equiv.mulLeft g) (α' g) := by
  choose v' hv' using block_channel S u
  have sec (A : Finset G) : ∃ f : (S.block A) →⋆ₐ[ℂ] Matrix (Config A F) (Config A F) ℂ,
      ∀ y, v' A (f y) = y := by
    have dim : Fintype.card (PairsOf (labels (U := A) r)) = Module.finrank ℂ (S.block A) := by
      rw [pair_count,hd,S.dimension]
    obtain ⟨f,_,hf⟩ := pinch_section _ (v' A) (block_word_law r S u h (v' A) (hv' A))
      (block_surjective S u (v' A) (hv' A) r h hs) dim
    exact ⟨f,hf⟩
  choose f hf using sec
  let q : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A F) :=
    fun A => ⟨v' A,homChannel (f A),hf A⟩
  let inc := fun A => (homChannel (A := (S.block A).toAlgebraData) (B := T)
    (S.incl A)).comp (q A).project
  let m := localUnits S.site S.commute u
  have hi : ∀ A i j, inc A (single i j 1) = tensorWord m i j := hv'
  refine ⟨q,tensorFamily m inc hi φ,fun A => ?_,fun g A => ?_⟩
  · apply channel_ext
    intro x
    rfl
  · refine ⟨mapConfig (Equiv.mulLeft g) A,?_⟩
    exact tensorFamily_shift m (Equiv.mulLeft g) (S.shift g)
      (fun a i j => (S.shifted g a _).symm) inc hi φ (α' g) (he g) A

end
end Entropy
