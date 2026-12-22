import Entropy.Matrix.PackedWord
import Entropy.Matrix.OffsetRange
import Entropy.Matrix.ScaledBlockEntropy
namespace Entropy
open Finset FreeGroup
noncomputable section
set_option maxHeartbeats 1200000
local notation "Γ" => FreeGroup Unit
variable {F : Type} {n : ℕ} [NeZero n] (j : ZMod n)

open Matrix
variable {T : AlgebraData} (S : TensorSystem Γ T) [Fintype F] [DecidableEq F]
  (u : Channel (fullMatrix (Config (lineBlock n) F)) (S.block (lineBlock n)).toAlgebraData)
  (s : SiteUnits Γ F T)
  (hu : ∀ x y, S.incl (lineBlock n) (u (single x y 1)) = tensorWord s x y)
  (hs : ∀ g a i k, s.unit (g*a) i k = S.shift g (s.unit a i k))

variable {M : AlgebraData} (φ : Channel T M)
  (v : ChannelFamily M (fun A : Finset Γ => Config A (Option (Config (lineBlock n) F))))
  (hv : ∀ A (x y : Config A (Option (Config (lineBlock n) F))), v.ch A (single x y 1) =
        (n : ℝ)⁻¹ • ∑ j : ZMod n, φ (tensorWord (offsetUnits S u j) x y))
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : VectorPairing M H)
  [Nonempty F]

theorem matrix_marginal_entry {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (w : Channel (fullMatrix I) M) (a b : I) :
    (marginalA (jointDensity p w w)).matrix a b = p.form (w (single b a 1)) 1 := by
  simpa [trace_mul_single] using pairing_left p w w (single b a 1)

include hu hs hv in
theorem offset_entropy
    (w : ChannelFamily M (fun A : Finset Γ => Config A F))
    (hw : ∀ A x y, w.ch A (single x y 1) = φ (tensorWord s x y))
    (A : Finset Γ) (ha : lineBlock n ⊆ A) :
    lineEntropy p v A = spectralSum (fun _ : ZMod n => (n : ℝ)⁻¹) +
      ∑ k : ZMod n, (n : ℝ)⁻¹ * lineEntropy p w (offsetCover k A) := by
  let E := packingEmbedding n F A ha
  let ρ := marginalA (jointDensity p (v.ch A) (v.ch A))
  let σ := fun k : ZMod n => marginalA (jointDensity p (w.ch (offsetCover k A)) (w.ch (offsetCover k A)))
  let W := fun k : ZMod n => tensorWord (offsetUnits S u k) (A := A)
  have en (x y) : ρ.matrix x y =
      p.form ((n : ℝ)⁻¹ • ∑ k, φ (W k y x)) 1 := by
    rw [matrix_marginal_entry,hv]
  refine embedded_block_entropy (fun k : ZMod n => Config (offsetCover k A) F)
    ρ E (fun _ => (n : ℝ)⁻¹) σ ?_ ?_ ?_
  · intro x y hy
    have hz (k) : W k y x = 0 := by
      by_contra h
      obtain ⟨z,hz⟩ := valid_pack k A y (offset_nonzero k S u A _ _ h).1
      exact hy ⟨⟨k,z⟩,hz⟩
    rw [en]
    simp [hz]
  · intro a b hab x y
    have hz (k) : W k (E ⟨b,y⟩) (E ⟨a,x⟩) = 0 := by
      by_contra h
      obtain ⟨h₁,h₂⟩ := offset_nonzero k S u A _ _ h
      exact hab ((offset_unique a ha (pack_valid a A x) h₂).trans
        (offset_unique b ha (pack_valid b A y) h₁).symm)
    rw [en]
    simp [hz]
  intro a x y
  rw [en,sum_eq_single a]
  · have he : W a (E ⟨a,y⟩) (E ⟨a,x⟩) = tensorWord s y x := packed_word a S u s hu hs A y x
    rw [he,← hw,← Complex.coe_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact congrArg (fun z => ((↑((n : ℝ)⁻¹) : ℂ) * z))
      (matrix_marginal_entry p (w.ch (offsetCover a A)) x y).symm
  · intro k _ hk
    have hz : W k (E ⟨a,y⟩) (E ⟨a,x⟩) = 0 := by
      by_contra h
      exact hk (offset_unique k ha (offset_nonzero k S u A _ _ h).1 (pack_valid a A y))
    rw [hz,map_zero]
  simp
end
end Entropy
