import Entropy.Matrix.TripleFixed
import Entropy.Matrix.StandardTransfer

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

def finiteCorner : E →L[ℂ] F :=
  (oneSlot j).comp (P.comp (fstL 2 ℂ H K)) +
    (oneSlot i).comp (Q.comp (sndL 2 ℂ H K))

theorem finite_corner_adjoint (y : F) :
    ContinuousLinearMap.adjoint (finiteCorner i j P Q) y =
      toLp 2 (ContinuousLinearMap.adjoint P (y j),ContinuousLinearMap.adjoint Q (y i)) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪y,oneSlot j (P x.ofLp.1) + oneSlot i (Q x.ofLp.2)⟫_ℂ = _
  rw [inner_add_right,finite_slot_pair,finite_slot_pair,prod_inner_apply,ofLp_toLp]
  simp only [ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace L] in
theorem finite_corner_column (x : H) :
    finiteCorner i j P Q (firstColumn x) = oneSlot j (P x) := by
  change oneSlot j (P x) + oneSlot i (Q 0) = _
  rw [map_zero,map_zero,add_zero]

variable (B : VonNeumannAlgebra L) (u : PiLp 2 (fun _ : ι => L))
  [Star α] (A : α → L →L[ℂ] L) (f : α → H) (g : α → K)

omit [CompleteSpace H] [CompleteSpace K] in
theorem finite_corner_push (hm : ∀ a, A a ∈ B) (ha : ∀ a, star (A a) = A (star a))
    (hp : ∀ a, P (f a) = A a (u i)) (hq : ∀ a, Q (g a) = A a (u j)) (a : α) :
    finiteCorner i j P Q (toLp 2 (f a,g (star a))) ∈ realOrbit (finiteRows B ι) u := by
  let X := rowBlock j i (A a)
  have hx := row_block_mem B j i (hm a)
  have hs : star (X + star X) = X + star X := IsSelfAdjoint.add_star_self X
  have he : (X + star X) u = finiteCorner i j P Q (toLp 2 (f a,g (star a))) := by
    unfold X
    rw [row_block_star,ha]
    change oneSlot j (A a (u i)) + oneSlot i (A (star a) (u j)) =
      oneSlot j (P (f a)) + oneSlot i (Q (g (star a)))
    rw [hp,hq]
  rw [← he]
  exact real_orbit_mem _ _ ⟨⟨X + star X,(finiteRows B ι).toStarSubalgebra.add_mem hx
    ((finiteRows B ι).toStarSubalgebra.star_mem' hx)⟩,Subtype.ext hs⟩

omit [Star α] in
theorem finite_corner_extract (hs : ∀ X ∈ B, ∃ a, X = A a)
    (hp : ∀ a k, ContinuousLinearMap.adjoint P (A a (u k)) =
      if k = i then f a else 0) (X : F →L[ℂ] F) (hx : X ∈ finiteRows B ι)
    (a : α) (he : rowEntry j i X = A a) :
    ContinuousLinearMap.adjoint P (X u j) = f a := by
  rw [finite_entry_decomposition u X j,map_sum,Finset.sum_eq_single i]
  · rw [he,hp,if_pos rfl]
  · intro k _ hk
    obtain ⟨b,hb⟩ := hs _ (row_entry_mem B j k hx)
    rw [hb,hp,if_neg hk]
  · simp

theorem finite_corner_transfer
    (hm : ∀ a, A a ∈ B) (ha : ∀ a, star (A a) = A (star a))
    (hs : ∀ X ∈ B, ∃ a, X = A a)
    (hp : ∀ a, P (f a) = A a (u i)) (hq : ∀ a, Q (g a) = A a (u j))
    (hp' : ∀ a k, ContinuousLinearMap.adjoint P (A a (u k)) =
      if k = i then f a else 0)
    (hq' : ∀ a k, ContinuousLinearMap.adjoint Q (A a (u k)) =
      if k = j then g a else 0)
    (S : StandardSubspace E) (W : StandardSubspace F)
    (hS : (S.toClosedSubmodule : Set E) =
      closure (Set.range (fun a => toLp 2 (f a,g (star a)))))
    (hW : W.toClosedSubmodule = realOrbit (finiteRows B ι) u) :
    preservesStandard (finiteCorner i j P Q) S W := by
  constructor
  · intro x hx
    rw [hW]
    change x ∈ (S.toClosedSubmodule : Set E) at hx
    rw [hS] at hx
    refine closure_minimal (t := finiteCorner i j P Q ⁻¹'
      (realOrbit (finiteRows B ι) u : Set F)) ?_
      ((realOrbit _ _).isClosed.preimage (finiteCorner i j P Q).continuous) hx
    rintro _ ⟨a,rfl⟩
    exact finite_corner_push i j P Q B u A f g hm ha hp hq a
  intro y hy
  rw [hW] at hy
  refine closure_minimal (s := Set.range (realOrbitMap (finiteRows B ι) u))
    (t := ContinuousLinearMap.adjoint (finiteCorner i j P Q) ⁻¹' (S.toClosedSubmodule : Set E))
    ?_ (S.toClosedSubmodule.isClosed.preimage (ContinuousLinearMap.adjoint
      (finiteCorner i j P Q)).continuous) hy
  rintro _ ⟨X,rfl⟩
  let Y := X.val.val
  have hx : Y ∈ finiteRows B ι := X.val.property
  have hy' : star Y = Y := congrArg Subtype.val X.property
  obtain ⟨a,he⟩ := hs _ (row_entry_mem B j i hx)
  have he' : rowEntry i j Y = A (star a) := by
    rw [← ha,← he,← row_entry_star,hy']
  change ContinuousLinearMap.adjoint (finiteCorner i j P Q) (Y u) ∈ (S.toClosedSubmodule : Set E)
  rw [finite_corner_adjoint,finite_corner_extract i j P B u A f hs hp' Y hx a he,
    finite_corner_extract j i Q B u A g hs hq' Y hx (star a) he',hS]
  exact subset_closure (Set.mem_range_self a)
end
end Entropy
