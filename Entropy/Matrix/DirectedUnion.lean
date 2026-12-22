import Entropy.Matrix.SiteIntegral

namespace Entropy
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : Set (VonNeumannAlgebra H)) (hn : D.Nonempty) (hd : DirectedOn (· ≤ ·) D)

def directedUnion (hn : D.Nonempty) (hd : DirectedOn (· ≤ ·) D) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {x | ∃ B ∈ D, x ∈ B}
  add_mem' := by
    rintro x y ⟨B,hb,hx⟩ ⟨C,hc,hy⟩
    obtain ⟨E,he,h₁,h₂⟩ := hd B hb C hc
    exact ⟨E,he,E.add_mem (h₁ hx) (h₂ hy)⟩
  mul_mem' := by
    rintro x y ⟨B,hb,hx⟩ ⟨C,hc,hy⟩
    obtain ⟨E,he,h₁,h₂⟩ := hd B hb C hc
    exact ⟨E,he,E.mul_mem (h₁ hx) (h₂ hy)⟩
  algebraMap_mem' := by
    intro c
    obtain ⟨B,hb⟩ := hn
    exact ⟨B,hb,B.toStarSubalgebra.algebraMap_mem c⟩
  star_mem' := by
    rintro x ⟨B,hb,hx⟩
    exact ⟨B,hb,B.toStarSubalgebra.star_mem' hx⟩

variable (U : StarSubalgebra ℂ (H →L[ℂ] H))

local instance normClosedCStar : CStarAlgebra U.topologicalClosure where

def normClosedData : AlgebraData where
  carrier := U.topologicalClosure
  order := CStarAlgebra.spectralOrder _
  starOrder := CStarAlgebra.spectralOrderedRing _

def normClosedRep : normClosedData U →⋆ₐ[ℂ] (H →L[ℂ] H) := U.topologicalClosure.subtype

theorem directed_sup_le :
    sSup D ≤ normalClosure (normClosedRep (directedUnion D hn hd)) := by
  apply sSup_le
  intro B hb x hx
  let V := directedUnion D hn hd
  have hu : x ∈ V := ⟨B,hb,hx⟩
  exact normalClosure_contains (normClosedRep V)
    (⟨x,StarSubalgebra.le_topologicalClosure V hu⟩ : V.topologicalClosure)

end
end Entropy
