import Entropy.Matrix.OrbitEntropy

namespace Entropy
open VonNeumannAlgebra
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (v : H) {A N C : VonNeumannAlgebra H}

theorem factor_chain_supported (hm : matrixFactor A) (hn : matrixFactor N)
    (h : A ≤ N.commutant) (hc : A ⊔ N ≤ C.commutant) (hv : ‖v‖ = 1)
    (hp : orbitSupport (A ⊔ N ⊔ C) v ∈ C) :
    factorEntropy v (A ⊔ N) C = factorEntropy v N C + factorEntropy v A (N ⊔ C) := by
  let M := A ⊔ N ⊔ C
  letI := orbit_nontrivial M v hv
  have ha : A ≤ M := le_sup_left.trans le_sup_left
  have hb : N ≤ M := le_sup_right.trans le_sup_left
  have hd : C ≤ M := le_sup_right
  have he (x) (hx : x ∈ A ⊔ N) : Commute (orbitSupport M v) x :=
    mem_commutant_iff.mp (hc hx) _ hp
  have ea := fun x (hx : x ∈ A) => he x ((show A ≤ A ⊔ N from le_sup_left) hx)
  have eb := fun x (hx : x ∈ N) => he x ((show N ≤ A ⊔ N from le_sup_right) hx)
  have h₁ := orbit_join_factor M v ha hb h ea hm
  have h₂ := orbit_join_factor M v le_sup_left hd hc he (join_matrix_factor hm hn h)
  have h₃ := orbit_join_factor M v hb hd (le_sup_right.trans hc) eb hn
  have hm' := orbit_matrix_factor M v ha ea hm
  have hn' := orbit_matrix_factor M v hb eb hn
  have hh := orbit_algebra_commutant M v ha hb h ea
  have hk := orbit_algebra_commutant M v le_sup_left hd hc he
  rw [h₁] at hk
  have hcy := orbit_algebra_cyclic M v
  have hs := orbit_algebra_separating M v
  have hj : orbitAlgebra M v M =
      orbitAlgebra M v A ⊔ orbitAlgebra M v N ⊔ orbitAlgebra M v C :=
    h₂.trans (by rw [h₁])
  rw [hj] at hcy hs
  have ha' : A ≤ (N ⊔ C).commutant :=
    vn_commute_flip (sup_le (vn_commute_flip h) (vn_commute_flip (le_sup_left.trans hc)))
  rw [← orbit_factor_entropy M v le_sup_left hd hc he (join_matrix_factor hm hn h) hv hp,
    ← orbit_factor_entropy M v hb hd (le_sup_right.trans hc) eb hn hv hp,
    ← orbit_factor_entropy M v ha (sup_le hb hd) ha' ea hm hv
      ((show C ≤ N ⊔ C from le_sup_right) hp),h₁,h₃]
  exact factor_chain_cyclic_separating _ hm' hn' hh hk hv hcy hs
end
end Entropy
