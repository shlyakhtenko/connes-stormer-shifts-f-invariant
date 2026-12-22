import Entropy.Matrix.Reference

namespace Entropy
open Matrix Finset Real
open scoped ComplexOrder Kronecker
noncomputable section
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ]

def relabel (e : κ ≃ ι) (ρ : Density ι) : Density κ where
  matrix := ρ.matrix.submatrix e e
  positive := ρ.positive.submatrix e
  normalized := (e.sum_comp fun i => ρ.matrix i i).trans ρ.normalized

variable [DecidableEq ι] [DecidableEq κ]

def relabelU (e : κ ≃ ι) (u : unitary (Matrix ι ι ℂ)) : unitary (Matrix κ κ ℂ) :=
  ⟨u.val.submatrix e e, by
    have hs : star (u.val.submatrix e e) = (star u.val).submatrix e e :=
      conjTranspose_submatrix _ _ _
    constructor <;> rw [hs,submatrix_mul_equiv] <;> simp [submatrix_one_equiv]⟩

theorem relabel_rotate (e : κ ≃ ι) (u : unitary (Matrix ι ι ℂ)) (ρ : Density ι) :
    (rotate (relabel e ρ) (relabelU e u)).matrix = (rotate ρ u).matrix.submatrix e e := by
  change u.val.submatrix e e * ρ.matrix.submatrix e e * star (u.val.submatrix e e) = _
  rw [star_eq_conjTranspose,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

theorem relabel_entropy (e : κ ≃ ι) (ρ : Density ι) :
    vonEntropy (relabel e ρ) = vonEntropy ρ := by
  have he : (relabel e ρ).matrix.charpoly = ρ.matrix.charpoly :=
    charpoly_reindex e.symm ρ.matrix
  have h := congrArg Polynomial.roots he
  rw [(relabel e ρ).positive.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues] at h
  have h' := congrArg (fun s : Multiset ℂ => (s.map (fun z => negMulLog z.re)).sum) h
  simp only [Multiset.map_map,Function.comp_def] at h'
  exact h'

variable [Fintype τ] [DecidableEq τ]

theorem regroup_reference (e : τ ≃ ι × κ) (ρ : Density (ι × κ)) :
    Supported (relabel e ρ) (relabel e (reference ρ)) ∧
    relEntropy (relabel e ρ) (relabel e (reference ρ)) = mutualInfo ρ := by
  let u := productRotation ρ
  have hd : (rotate (relabel e (reference ρ)) (relabelU e u)).matrix =
      diagFun (prodWeights ρ ∘ e) id := by
    rw [relabel_rotate,reference_diagonal]
    exact submatrix_diagonal_equiv _ _
  constructor
  · apply support_of_avg _ _ _ _ hd
    intro i h
    rw [relabel_rotate,submatrix_apply]
    exact joint_vanish ρ (e i).1 (e i).2 h
  · have ha := avg_change (relabel e ρ) _ _ _ hd log
    have he : testAverage (relabel e ρ) (relabelU e u) (prodWeights ρ ∘ e) log =
        testAverage ρ u (prodWeights ρ) log := by
      unfold testAverage
      rw [relabel_rotate]
      exact e.sum_comp (fun i => ((rotate ρ u).matrix i i).re * log (prodWeights ρ i))
    rw [avg_expand,he,reference_log] at ha
    simp only [relEntropy,logPath,zero_mul,add_zero,ha,mutualInfo,relabel_entropy]
    ring

def pairAB (ρ : Density (ι × κ × τ)) :=
  marginalA (relabel (Equiv.prodAssoc ι κ τ) ρ)

def singleB (ρ : Density (ι × κ × τ)) := marginalA (marginalB ρ)

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] in
theorem pairAB_A (ρ : Density (ι × κ × τ)) : marginalA (pairAB ρ) = marginalA ρ := by
  apply density_ext
  ext i j
  simp only [pairAB,marginalA_entry,Fintype.sum_prod_type,relabel,submatrix_apply]
  rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] in
theorem pairAB_B (ρ : Density (ι × κ × τ)) : marginalB (pairAB ρ) = singleB ρ := by
  apply density_ext
  ext i j
  simp only [pairAB,singleB,marginalA_entry,marginalB_entry]
  rw [sum_comm]
  rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] in
theorem pairAB_reference (ρ : Density (ι × κ × τ)) :
    pairAB (reference ρ) = reference (pairAB ρ) := by
  unfold reference
  rw [pairAB_A,pairAB_B]
  apply density_ext
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [pairAB,marginalA_entry]
  change ∑ m, (marginalA ρ).matrix i k * (marginalB ρ).matrix (j,m) (l,m) =
    (marginalA ρ).matrix i k * (marginalA (marginalB ρ)).matrix j l
  rw [← Finset.mul_sum,marginalA_entry (marginalB ρ)]

theorem discard_last (ρ : Density (ι × κ × τ)) :
    mutualInfo (pairAB ρ) ≤ mutualInfo ρ := by
  obtain ⟨hs,he⟩ := regroup_reference (Equiv.prodAssoc ι κ τ) ρ
  have hm : Supported (pairAB ρ) (pairAB (reference ρ)) := by
    rw [pairAB_reference]
    exact reference_supported _
  have h := relative_partial_trace hs hm
  change relEntropy (pairAB ρ) (pairAB (reference ρ)) ≤ _ at h
  rwa [pairAB_reference,relative_reference,he] at h

theorem strong_subadditivity (ρ : Density (ι × κ × τ)) :
    vonEntropy ρ + vonEntropy (singleB ρ) ≤
      vonEntropy (pairAB ρ) + vonEntropy (marginalB ρ) := by
  have h := discard_last ρ
  rw [mutualInfo,mutualInfo,pairAB_A,pairAB_B] at h
  linarith

end
end Entropy
