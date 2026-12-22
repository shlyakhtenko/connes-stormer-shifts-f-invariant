import Entropy.Matrix.ModuleVariationalAmplify
namespace Entropy
open VonNeumannAlgebra WithLp
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {H K ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] (B : VonNeumannAlgebra H) (ξ : H)
  (N : VonNeumannAlgebra K) (V : ι → H →L[ℂ] K)

def frameEntry (i j : ι) (y : K →L[ℂ] K) := (V i).adjoint.comp (y.comp (V j))
def frameBlock (i j : ι) (x : H →L[ℂ] H) := (V i).comp (x.comp (V j).adjoint)
def framePoint := WithLp.toLp 2 (fun i => V i ξ)

variable (hV : ∀ z, ∑ i, V i ((V i).adjoint z) = z)
  (hc : ∀ i j, (V i).adjoint.comp (V j) ∈ stateCentralizer B ξ)
  (he : ∀ y ∈ N, ∀ i j, frameEntry V i j y ∈ B)
  (hb : ∀ x ∈ B, ∀ i j, frameBlock V i j x ∈ N)

omit [DecidableEq ι] in
include hV hc in
theorem module_frame_left (i j : ι) (x : H →L[ℂ] H) (y : K →L[ℂ] K)
    (hx : x ∈ B) (hy : ∀ i j, frameEntry V i j y ∈ B) :
    vecForm (framePoint ξ V) (amplifyHom ι (H := K) (frameBlock V i j x * y)) =
      vecForm ξ (x * frameEntry V j i y) := by
  change ⟪framePoint ξ V,amplify (frameBlock V i j x * y) (framePoint ξ V)⟫_ℂ = _
  rw [PiLp.inner_apply]
  calc
    _ = ∑ k, ⟪ξ,x ((V j).adjoint (y (V k ((V k).adjoint (V i ξ)))))⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro k _
      change ⟪V k ξ,V i (x ((V j).adjoint (y (V k ξ))))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact ((stateCentralizer_iff _ _ _).mp (hc k i)).2 _ (B.mul_mem hx (hy j k))
    _ = _ := by rw [← inner_sum,← map_sum,← map_sum,← map_sum,hV]; rfl

omit [DecidableEq ι] in
include hV hc in
theorem module_frame_right (i j : ι) (x : H →L[ℂ] H) (y : K →L[ℂ] K)
    (hx : x ∈ B) (hy : ∀ i j, frameEntry V i j y ∈ B) :
    vecForm (framePoint ξ V) (amplifyHom ι (H := K) (y * frameBlock V i j x)) =
      vecForm ξ (frameEntry V j i y * x) := by
  change ⟪framePoint ξ V,amplify (y * frameBlock V i j x) (framePoint ξ V)⟫_ℂ = _
  rw [PiLp.inner_apply]
  calc
    _ = ∑ k, ⟪ξ,(V j).adjoint (V k ((V k).adjoint (y (V i (x ξ)))))⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro k _
      change ⟪V k ξ,y (V i (x ((V j).adjoint (V k ξ))))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact (((stateCentralizer_iff _ _ _).mp (hc j k)).2 _ (B.mul_mem (hy k i) hx)).symm
    _ = _ := by rw [← inner_sum,← map_sum,hV]; rfl

omit [DecidableEq ι] in
include hV in
theorem module_frame_expansion (y : K →L[ℂ] K) :
    ∑ i, ∑ j, frameBlock V i j (frameEntry V i j y) = y := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.sum_apply,frameBlock,frameEntry,ContinuousLinearMap.comp_apply]
  simp only [← map_sum,hV]

variable [Nonempty ι]
local notation "Φ" => framePoint ξ V
local notation "π" => amplifyHom ι (H := K)

include hV hc he hb in
theorem module_frame_eigen (i j : ι) {x : H →L[ℂ] H} {t : ℝ} (hx : stateEigen B ξ t x) :
    stateEigen (amplifiedAlgebra ι N) Φ t (π (frameBlock V i j x)) := by
  refine ⟨amplified_mem ι N (hb _ hx.1 _ _),?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := amplified_rep ι N hz
  change vecForm Φ (π _ * π y) = _ * vecForm Φ (π y * π _)
  rw [← map_mul,← map_mul,module_frame_left B ξ V hV hc _ _ _ _ hx.1 (he _ hy),
    module_frame_right B ξ V hV hc _ _ _ _ hx.1 (he _ hy)]
  exact hx.2 _ (he y hy _ _)

include hV hc he hb in
theorem module_frame_central (y : K →L[ℂ] K) (hy : y ∈ N) :
    π y ∈ stateCentralizer (amplifiedAlgebra ι N) Φ ↔
      ∀ i j, frameEntry V i j y ∈ stateCentralizer B ξ := by
  rw [stateCentralizer_iff]
  constructor
  · intro h i j
    refine (stateCentralizer_iff _ _ _).mpr ⟨he _ hy i j,?_⟩
    intro x hx
    have h' : vecForm Φ (π y * π (frameBlock V j i x)) =
        vecForm Φ (π (frameBlock V j i x) * π y) :=
      h.2 _ (amplified_mem ι N (hb _ hx j i))
    rw [← map_mul,← map_mul,module_frame_left B ξ V hV hc _ _ _ _ hx (he _ hy),
      module_frame_right B ξ V hV hc _ _ _ _ hx (he _ hy)] at h'
    exact h'
  intro h
  refine ⟨amplified_mem ι N hy,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := amplified_rep ι N hz
  change vecForm Φ (π y * π x) = vecForm Φ (π x * π y)
  rw [← module_frame_expansion V hV x]
  simp only [map_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_mul,← map_mul,module_frame_left B ξ V hV hc _ _ _ _ (he _ hx i j) (he _ hy),
    module_frame_right B ξ V hV hc _ _ _ _ (he _ hx i j) (he _ hy)]
  exact ((stateCentralizer_iff _ _ _).mp (h j i)).2 _ (he _ hx i j)

include hV hc he hb in
theorem module_frame_test
    (ht : ∀ a ∈ B, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen B ξ t x →
      vecForm ξ (a*x) = vecForm ξ (x*a)) → a ∈ stateCentralizer B ξ)
    (a : PiLp 2 (fun _ : ι => K) →L[ℂ] PiLp 2 (fun _ : ι => K))
    (ha : a ∈ amplifiedAlgebra ι N)
    (h : ∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen (amplifiedAlgebra ι N) Φ t x →
      vecForm Φ (a*x) = vecForm Φ (x*a)) :
    a ∈ stateCentralizer (amplifiedAlgebra ι N) Φ := by
  obtain ⟨y,hy,rfl⟩ := amplified_rep ι N ha
  apply (module_frame_central B ξ N V hV hc he hb y hy).mpr
  intro i j
  apply ht _ (he _ hy i j)
  intro t hn x hx
  have hh := h t hn _ (module_frame_eigen B ξ N V hV hc he hb j i hx)
  change vecForm Φ (π y * π (frameBlock V j i x)) = vecForm Φ (π (frameBlock V j i x) * π y) at hh
  rw [← map_mul,← map_mul,module_frame_left B ξ V hV hc _ _ _ _ hx.1 (he _ hy),
    module_frame_right B ξ V hV hc _ _ _ _ hx.1 (he _ hy)] at hh
  exact hh
include hV hc he hb in
theorem module_frame_masa
    (ht : ∀ a ∈ B, (∀ (t : ℝ), t ≠ 0 → ∀ x, stateEigen B ξ t x →
      vecForm ξ (a*x) = vecForm ξ (x*a)) → a ∈ stateCentralizer B ξ)
    {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {I : J → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
    (P : ∀ k, LabelPartition (I k) (operatorData K))
    (D : VonNeumannAlgebra K)
    (hp : sSup (Set.range (fun k => partitionAlgebra (P k))) = D)
    (hm : Monotone (fun k => partitionAlgebra (P k)))
    (hs : D ≤ N)
    (h₁ : ∀ x ∈ D, ∀ i j, frameEntry V i j x ∈ stateCentralizer B ξ)
    (h₂ : ∀ x ∈ N, (∀ i j, frameEntry V i j x ∈ stateCentralizer B ξ) →
      x ∈ D.commutant → x ∈ D)
    (x : K →L[ℂ] K) (hx : x ∈ N) (hy : x ∈ D.commutant) : x ∈ D := by
  refine module_amplify_masa ι N P D hp hm Φ ?_ ?_
    (module_frame_test B ξ N V hV hc he hb ht) x hx hy
  · intro a ha
    exact (module_frame_central B ξ N V hV hc he hb a (hs ha)).mpr (h₁ a ha)
  intro a ha
  have ha' := (module_amplify_mem ι N a).mp ((stateCentralizer_iff _ _ _).mp ha).1
  exact h₂ a ha' ((module_frame_central B ξ N V hV hc he hb a ha').mp ha)
end
end Entropy
