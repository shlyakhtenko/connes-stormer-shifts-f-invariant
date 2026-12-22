import Entropy.Matrix.Output
import Entropy.Matrix.Continuity
namespace Entropy
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


theorem kraus_representation [Nonempty κ] (φ : MatrixChannel κ ι) :
    ∃ K : (κ × ι) → Matrix κ ι ℂ, ∀ X : Matrix κ κ ℂ,
      φ X = ∑ t, (K t)ᴴ * X * K t := by
  let o := Classical.arbitrary κ
  obtain ⟨b,hb⟩ := channel_gram φ (fun i => single o i 1)
  let K : (κ × ι) → Matrix κ ι ℂ := fun t => Matrix.of fun i r => b t.1 i t.2 r
  have h (i j : κ) : φ (single i j 1) = ∑ t, (K t)ᴴ * single i j (1 : ℂ) * K t := by
    have e := hb i j
    simp only [star_eq_conjTranspose,conjTranspose_single,star_one,
      single_mul_single_same,one_mul] at e
    rw [e,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    ext r s
    simp [K,Matrix.sum_apply,Matrix.mul_apply,single_apply,ite_and]
  refine ⟨K,fun X => ?_⟩
  induction X using Matrix.induction_on' with
  | h_zero =>
    have he : φ 0 = 0 := map_zero φ.cp
    simp [he]
  | h_add A B ha hb' =>
    have he : φ (A+B) = φ A + φ B := map_add φ.cp _ _
    simp only [he,ha,hb',Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  | h_std_basis i j z =>
    have he : φ (single i j z) = z • φ (single i j 1) := by
      simpa [Matrix.smul_single] using (map_smul φ.cp z (single i j 1))
    rw [he,h,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Matrix.smul_mul,← Matrix.mul_smul,Matrix.smul_single,smul_eq_mul,mul_one]

open scoped CStarAlgebra Matrix.Norms.L2Operator
local instance matrixCStar (δ : Type) [Fintype δ] [DecidableEq δ] :
    CStarAlgebra (Matrix δ δ ℂ) := (fullMatrix δ).algebra

variable {τ : Type} [Fintype τ]
def krausMap (K : τ → Matrix κ ι ℂ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := ∑ t, (K t)ᴴ * X * K t
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z X := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

theorem kraus_positive [Nonempty ι] (K : τ → Matrix κ ι ℂ) (n : ℕ)
    (M : CStarMatrix (Fin n) (Fin n) (fullMatrix κ).carrier) (hM : 0 ≤ M) :
    0 ≤ M.map (krausMap K) := by
  obtain ⟨N,rfl⟩ := star_factor hM
  let o := Classical.arbitrary ι
  let P (a : κ) : Matrix ι κ ℂ := single o a 1
  have hp : ∑ a, (P a)ᴴ * P a = 1 := by
    simp only [P,conjTranspose_single,star_one,single_mul_single_same,one_mul]
    ext i j
    simp [Matrix.sum_apply,single_apply,ite_and,Matrix.one_apply]
  let B (t : τ) (a : κ) : CStarMatrix (Fin n) (Fin n) (fullMatrix ι).carrier :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => P a * N i j * K t)
  suffices e : (star N * N).map (krausMap K) = ∑ t, ∑ a, star (B t a) * B t a by
    rw [e]
    exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun a _ => star_mul_self_nonneg _
  ext i j : 1
  change krausMap K ((star N * N) i j) = _
  rw [CStarMatrix.mul_apply]
  let ev : CStarMatrix (Fin n) (Fin n) (fullMatrix ι).carrier →+ Matrix ι ι ℂ :=
    { toFun := fun X => X i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ∑ t, (K t)ᴴ * _ * K t = ev (∑ t, ∑ a, star (B t a) * B t a)
  simp only [_root_.map_sum]
  have hev (X : CStarMatrix (Fin n) (Fin n) (fullMatrix ι).carrier) : ev X = X i j := rfl
  simp only [hev,CStarMatrix.mul_apply,CStarMatrix.star_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  change _ = ∑ a, (P a * N k i * K t)ᴴ * (P a * N k j * K t)
  simp only [conjTranspose_mul,star_eq_conjTranspose,Matrix.mul_assoc]
  rw [← Matrix.mul_sum,← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc (P _)ᴴ (P _) _]
  rw [← Matrix.sum_mul,hp,Matrix.one_mul]


open scoped Kronecker
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem tensor_channel [Nonempty α] [Nonempty β] [Nonempty ι] [Nonempty κ]
    (u : MatrixChannel α ι) (v : MatrixChannel β κ) :
    ∃ Φ : MatrixChannel (α × β) (ι × κ), ActsLocally Φ u v := by
  obtain ⟨K,hK⟩ := kraus_representation u
  obtain ⟨L,hL⟩ := kraus_representation v
  let T : ((α × ι) × (β × κ)) → Matrix (α × β) (ι × κ) ℂ :=
    fun t => K t.1 ⊗ₖ L t.2
  have ht (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
      krausMap T (X ⊗ₖ Y) = u X ⊗ₖ v Y := by
    rw [hK,hL]
    change ∑ t, (T t)ᴴ * (X ⊗ₖ Y) * T t = _
    rw [Fintype.sum_prod_type]
    simp only [T,conjTranspose_kronecker,← mul_kronecker_mul]
    ext i j
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have h1 := ht 1 1
  have hu : u 1 = 1 := u.unital
  have hv : v 1 = 1 := v.unital
  rw [hu,hv,one_kronecker_one,one_kronecker_one] at h1
  exact ⟨⟨{ toLinearMap := krausMap T, map_cstarMatrix_nonneg' := kraus_positive T },h1⟩,ht⟩


theorem local_processing [Nonempty α] [Nonempty β] [Nonempty ι] [Nonempty κ]
    (u : MatrixChannel α ι) (v : MatrixChannel β κ) (μ : Density (ι × κ)) :
    ∃ ν : Density (α × β),
      (∀ (X : Matrix α α ℂ) (Y : Matrix β β ℂ),
        (ν.matrix * (X ⊗ₖ Y)).trace = (μ.matrix * (u X ⊗ₖ v Y)).trace) ∧
      marginalA ν = pullDensity u (marginalA μ) ∧
      marginalB ν = pullDensity v (marginalB μ) ∧
      mutualInfo ν ≤ mutualInfo μ := by
  obtain ⟨Φ,hΦ⟩ := tensor_channel u v
  have h := pulls_output Φ μ
  refine ⟨_,?_,(pulls_unique (pull_marginalA h hΦ)).symm,
    (pulls_unique (pull_marginalB h hΦ)).symm,data_processing h hΦ⟩
  intro X Y
  rw [← h, hΦ]

def matrixIdentity (δ : Type) [Fintype δ] [DecidableEq δ] : MatrixChannel δ δ where
  cp := { toLinearMap := LinearMap.id, map_cstarMatrix_nonneg' := fun _ _ h => h }
  unital := rfl

theorem conditional_processing [Nonempty β] [Nonempty ι] [Nonempty κ]
    (v : MatrixChannel β κ) (μ : Density (ι × κ)) :
    ∃ ν : Density (ι × β),
      (∀ (X : Matrix ι ι ℂ) (Y : Matrix β β ℂ),
        (ν.matrix * (X ⊗ₖ Y)).trace = (μ.matrix * (X ⊗ₖ v Y)).trace) ∧
      marginalA ν = marginalA μ ∧ conditionalEntropy μ ≤ conditionalEntropy ν := by
  obtain ⟨ν,h,hA,_,hle⟩ := local_processing (matrixIdentity ι) v μ
  have he : Pulls (matrixIdentity ι) (marginalA μ) (marginalA μ) := fun _ => rfl
  rw [pulls_unique he] at hA
  refine ⟨ν,h,hA,?_⟩
  unfold mutualInfo at hle
  rw [hA] at hle
  unfold conditionalEntropy
  linarith

end
end Entropy
