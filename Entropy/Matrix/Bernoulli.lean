import Entropy.Matrix.Recovery
import Entropy.Matrix.ProductAction
import Entropy.Matrix.OneSite

namespace Entropy
open MeasureTheory Finset
variable {G K : Type} [DecidableEq G] [Fintype K]

theorem word_mass_entropy (q : K → ℝ) (hq : ∑ i, q i = 1) (A : Finset G) :
    spectralSum (fun w : Config A K => ∏ i : A, q (w i)) = size A * spectralSum q := by
  induction A using Finset.induction_on with
  | empty =>
    letI : Unique (Config (∅ : Finset G) K) :=
      { default := fun i => False.elim (notMem_empty _ i.property)
        uniq := fun x => funext fun i => False.elim (notMem_empty _ i.property) }
    simp [spectralSum, size]
  | @insert g A hg ih =>
    let m := fun w : Config A K => ∏ i : A, q (w i)
    have hm : ∑ w, m w = 1 := by
      simpa [m,hq] using (Fintype.prod_sum (fun _ : A => q)).symm
    have hsplit (w : Config (insert g A) K) :
        (∏ i : ↥(insert g A), q (w i)) =
          q ((insertConfig hg).symm w).1 * m ((insertConfig hg).symm w).2 := by
      let b := fun i => if h : i ∈ insert g A then q (w ⟨i,h⟩) else 1
      have h : (∏ i ∈ insert g A, b i) = ∏ i : ↥(insert g A), q (w i) := by
        rw [← prod_attach]
        apply prod_congr attach_eq_univ
        intro i _
        exact dif_pos i.property
      rw [← h,prod_insert hg,← prod_attach]
      simp [b,m,insertConfig,mergeConfig]
    simp_rw [hsplit]
    conv_lhs => unfold spectralSum
    rw [(insertConfig (F := K) hg).symm.sum_comp
      (fun v => Real.negMulLog (q v.1 * m v.2))]
    change spectralSum (fun v : K × Config A K => q v.1 * m v.2) = _
    rw [spectral_product hq hm, show spectralSum m = _ from ih]
    simp [size,card_insert_of_notMem hg]
    ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type} [DecidableEq ι] [Fintype ι] [MulAction (FreeGroup ι) Ω]
  (mp : ∀ g : FreeGroup ι, MeasurePreserving (fun x : Ω => g • x) μ μ)
  [DecidableEq K] [Nonempty K]

theorem iid_action_value (p : Ω → K) (hp : ∀ i, MeasurableSet {x | p x = i})
    (hg : GeneratesModuloNull ι μ p) (q : K → ℝ) (hq : ∑ i, q i = 1)
    (hi : ∀ A w, μ.real (wordEvent (itinerary (ι := ι) p) A w) = ∏ i : A, q (w i)) :
    actionValue (probabilityPair μ) (functionPredual μ) (inducedAction mp) =
      some (spectralSum q : EReal) := by
  rw [probability_value mp p hp hg, partitionRate]
  simp_rw [hi,word_mass_entropy q hq,bernoulli_f]

open Matrix
variable {M : AlgebraData} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  (P : VectorPairing M H) (e : StrongDual ℂ X ≃ₗᵢ[ℂ] M)
  (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  {T : AlgebraData} (S : TensorSystem (FreeGroup ι) T)
  (d : K → Type) [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)]

local instance baseNonempty : Nonempty (Σ k, d k) :=
  ⟨⟨Classical.arbitrary K,Classical.arbitrary _⟩⟩

theorem bernoulli_from_product
    (r : ∀ A, MatrixRetract (S.block A).toAlgebraData (Config A (Σ k, d k)))
    (φ : Channel T M)
    (u : ChannelFamily M (fun A : Finset (FreeGroup ι) => Config A (Σ k, d k)))
    (hu : ∀ A, u.ch A = projectedRestriction S r φ A)
    (tu : ∀ g, Translates u (Equiv.mulLeft g) (α g))
    (hp : ∀ g a b, P.form (α g a) (α g b) = P.form a b)
    (symm : ∀ a b, P.form a b = P.form b a)
    (hn : ∀ a : M, ∃ x : X, ∀ b : M, P.form a b = e.symm b x)
    (hg : Generating e S α φ)
    (b : (Σ k, d k) → ℂ)
    (hs : (diagonal b)ᴴ = diagonal b) (ht : ((diagonal b)ᴴ * diagonal b).trace = 1)
    (hprod : ∀ A x y, (jointDensity P (u.ch A) (u.ch A)).matrix x y =
      ∏ i : A, (jointDensity (modularPair (hsModel (diagonal b) hs ht))
        (sitePinching d) (sitePinching d)).matrix (x.1 i,x.2 i) (y.1 i,y.2 i))
    (z : CenterRestriction P e α (probabilityPair μ) (functionPredual μ) (inducedAction mp))
    (p : Ω → K) (hm : ∀ i, MeasurableSet {x | p x = i})
    (hgen : GeneratesModuloNull ι μ p)
    (hi : ∀ A w, μ.real (wordEvent (itinerary (ι := ι) p) A w) =
      ∏ i : A, ∑ j : d (w i), Complex.normSq (b ⟨w i,j⟩)) :
    normalizedActionValue P e α _ _ _ z =
      some (spectralSum (fun i => Complex.normSq (b i)) : EReal) := by
  let q := fun k => ∑ j : d k, Complex.normSq (b ⟨k,j⟩)
  have hq : ∑ k, q k = 1 := by
    apply Complex.ofReal_injective
    simpa [q,diagonal_conjTranspose,diagonal_mul_diagonal,trace,Fintype.sum_sigma,
      Complex.mul_conj,mul_comm] using ht
  have ha := product_action_value P e α S r φ u hu tu hp symm hn hg _ hprod
  have hb := summand_entropy d b hs ht
  unfold matrixSiteEntropy at hb
  rw [hb.1,hb.2] at ha
  rw [normalizedActionValue,ha,iid_action_value mp p hm hgen q hq hi]
  exact bernoulli_normalize _ _

end Entropy
