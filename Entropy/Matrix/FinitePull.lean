import Entropy.Matrix.FiniteCorner

namespace Entropy
open WithLp VonNeumannAlgebra ClosedSubmodule
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {H K L ι α : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [Fintype ι] [DecidableEq ι] (i j : ι) (P : H →L[ℂ] L) (Q : K →L[ℂ] L)
local notation "F" => PiLp 2 (fun _ : ι => L)
local notation "E" => WithLp 2 (H × K)
variable (B : VonNeumannAlgebra L) (u : PiLp 2 (fun _ : ι => L))
  [Star α] (A : α → L →L[ℂ] L) (f : α → H) (g : α → K)

theorem finite_pull_mem
    (ha : ∀ a, star (A a) = A (star a))
    (hs : ∀ X ∈ B, ∃ a, X = A a)
    (hp' : ∀ a k, ContinuousLinearMap.adjoint P (A a (u k)) =
      if k = i then f a else 0)
    (hq' : ∀ a k, ContinuousLinearMap.adjoint Q (A a (u k)) =
      if k = j then g a else 0)
    (G : ClosedSubmodule ℝ E) (hg : ∀ a, toLp 2 (f a,g (star a)) ∈ G)
    (y : F) (hy : y ∈ realOrbit (finiteRows B ι) u) :
    ContinuousLinearMap.adjoint (finiteCorner i j P Q) y ∈ G := by
  refine closure_minimal (s := Set.range (realOrbitMap (finiteRows B ι) u))
    (t := ContinuousLinearMap.adjoint (finiteCorner i j P Q) ⁻¹' (G : Set E))
    ?_ (G.isClosed.preimage (ContinuousLinearMap.adjoint
      (finiteCorner i j P Q)).continuous) hy
  rintro _ ⟨X,rfl⟩
  let Y := X.val.val
  have hx : Y ∈ finiteRows B ι := X.val.property
  have hy' : star Y = Y := congrArg Subtype.val X.property
  obtain ⟨a,he⟩ := hs _ (row_entry_mem B j i hx)
  have he' : rowEntry i j Y = A (star a) := by
    rw [← ha,← he,← row_entry_star,hy']
  change ContinuousLinearMap.adjoint (finiteCorner i j P Q) (Y u) ∈ (G : Set E)
  rw [finite_corner_adjoint,finite_corner_extract i j P B u A f hs hp' Y hx a he,
    finite_corner_extract j i Q B u A g hs hq' Y hx (star a) he']
  exact hg a
end
end Entropy
