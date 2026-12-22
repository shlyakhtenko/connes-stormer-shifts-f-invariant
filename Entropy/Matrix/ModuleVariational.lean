import Entropy.Matrix.ModuleLabelCompression
import Entropy.Matrix.GeneralTree
import Entropy.Matrix.Rates
namespace Entropy
open VonNeumannAlgebra Filter Set Topology Real
noncomputable section
set_option maxHeartbeats 1300000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [DecidableEq ι] [Fintype ι]
local notation "G" => FreeGroup ι
local notation "D" => Finset (FreeGroup ι)

theorem module_variational_exchange [Nontrivial H] (v : H) (hv : ‖v‖ = 1)
    (W : G → VonNeumannAlgebra H)
    (hw : ∀ i, matrixFactor (W i)) (hc : ∀ i k, i ≠ k → W i ≤ (W k).commutant)
    (P : VonNeumannAlgebra H) (hp : P = (P ⊔ sitesJoin W Set.univ).commutant)
    (L : Finset (G ⊕ G) → ℝ) (hs : Submodular L)
    (hi : ∀ g A, L (A.map (simultaneous g).toEmbedding) = L A)
    (hc' : Conditional (fun B A => pairEval L A B) (fun A => siteConditional v W A P))
    (d : D → ℝ) (hd : Conditional (pairEval L) d)
    (t h : ℝ) (ht : Tendsto d atTop (𝓝 (log t)))
    (ha : ∀ A, pairEval L A ∅ = size A * h) :
    let b := fun B => pairEval L ∅ B
    f d = (((1 - (Fintype.card ι : ℝ))*log t : ℝ) : EReal) ∧
    f b - f d = f b + ((((Fintype.card ι : ℝ) - 1)*log t : ℝ) : EReal) ∧
    f b - f d ≤ (h : EReal) := by
  intro b
  obtain ⟨⟨_,_,ci⟩,⟨_,ds,di⟩,_,_,e,e'⟩ := exchange_exhaustions hs hi hc' hd
  have he := module_label_rate ds di ht
  have hn := general_symmetric_tree v hv W hw hc P hp ci
  have heq := e'.symm.trans e
  rw [funext ha,bernoulli_f] at heq
  refine ⟨he,?_,EReal.sub_le_of_le_add ?_⟩
  · rw [he,sub_eq_add_neg,← EReal.coe_neg,← neg_mul,neg_sub]
  exact (le_add_of_nonneg_right hn).trans_eq heq

theorem module_variational_maximum {A : Type*} (admissible : A → Prop)
    (b d : A → D → ℝ) (t : A → ℝ) (h : ℝ)
    (bound : ∀ x, admissible x →
      f (d x) = (((1 - (Fintype.card ι : ℝ))*log (t x) : ℝ) : EReal) ∧
      f (b x) - f (d x) ≤ (h : EReal))
    (x₀ : A) (hx : admissible x₀) (ht : t x₀ = 1) (hb : f (b x₀) = (h : EReal)) :
    IsGreatest ((fun x => f (b x) - f (d x)) '' {x | admissible x}) (h : EReal) ∧
    IsGreatest ((fun x => f (b x) + ((((Fintype.card ι : ℝ)-1)*log (t x) : ℝ) : EReal)) ''
      {x | admissible x}) (h : EReal) := by
  have eq (x) (ha : admissible x) : f (b x) - f (d x) =
      f (b x) + ((((Fintype.card ι : ℝ)-1)*log (t x) : ℝ) : EReal) := by
    rw [(bound x ha).1,sub_eq_add_neg,← EReal.coe_neg,← neg_mul,neg_sub]
  have hw : f (b x₀) - f (d x₀) = (h : EReal) := by rw [eq x₀ hx,ht,hb]; simp
  constructor
  · refine ⟨⟨x₀,hx,hw⟩,?_⟩
    rintro _ ⟨x,ha,rfl⟩
    exact (bound x ha).2
  refine ⟨⟨x₀,hx,(eq x₀ hx).symm.trans hw⟩,?_⟩
  rintro _ ⟨x,ha,rfl⟩
  exact (eq x ha).symm.le.trans (bound x ha).2
end
end Entropy
