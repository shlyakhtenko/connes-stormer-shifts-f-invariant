import Entropy.Matrix.SiteDiagonal

namespace Entropy
open Matrix Filter
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : I → Circle)


variable {J : Type} (u : J → H →L[ℂ] H)

def finiteDiagonal (F : Finset J) := (F.toList.map u).prod

theorem finite_diagonal_mem {M : VonNeumannAlgebra H} {ξ : H}
    (hu : ∀ i, u i ∈ unitary (H →L[ℂ] H)) (hc : ∀ i, u i ∈ stateCentralizer M ξ)
    (F : Finset J) :
    finiteDiagonal u F ∈ unitary (H →L[ℂ] H) ∧ finiteDiagonal u F ∈ stateCentralizer M ξ := by
  unfold finiteDiagonal
  induction F.toList with
  | nil => exact ⟨one_mem _,(stateCentralizer M ξ).one_mem⟩
  | cons i L h =>
    exact ⟨mul_mem (hu i) h.1,(stateCentralizer M ξ).mul_mem (hc i) h.2⟩

omit [CompleteSpace H] in
theorem finite_diagonal_phase (j : J) (x : H →L[ℂ] H) (c : Circle)
    (he : u j*x = (c : ℂ) • (x*u j)) (ho : ∀ i, i ≠ j → u i*x = x*u i) :
    eventualPhase atTop (finiteDiagonal u) x c := by
  classical
  filter_upwards [eventually_ge_atTop ({j} : Finset J)] with F hF
  have aux (L : List J) (h : j ∉ L) : (L.map u).prod*x = x*(L.map u).prod := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.prod_cons,mul_assoc,ih (fun h' => h (List.mem_cons_of_mem _ h')),← mul_assoc,
        ho i (by grind),mul_assoc]
  have k (L : List J) (hd : L.Nodup) (hj : j ∈ L) :
      (L.map u).prod*x = (c : ℂ) • (x*(L.map u).prod) := by
    induction L with
    | nil => simp at hj
    | cons i L ih =>
      obtain ⟨hi,hL⟩ := List.nodup_cons.mp hd
      rw [List.map_cons,List.prod_cons,mul_assoc]
      rcases List.mem_cons.mp hj with rfl|hm
      · rw [aux L hi,← mul_assoc,he,smul_mul_assoc,mul_assoc]
      · rw [ih hL hm,mul_smul_comm,← mul_assoc,ho i (by grind),mul_assoc]
  exact k F.toList (Finset.nodup_toList _) (Finset.mem_toList.mpr (hF (Finset.mem_singleton_self _)))

theorem site_phase (F : J → Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hc : ∀ i j, i ≠ j → ∀ X Y, Commute (F i X) (F j Y))
    (z : J → I → Circle) (j : J) (a b : I) :
    eventualPhase atTop (finiteDiagonal (fun i => siteDiagonal (F i) (z i)))
      (siteUnit (F j) a b) (z j a / z j b) := by
  apply finite_diagonal_phase _ j
  · rw [diagonal_left,diagonal_right,smul_smul,← Circle.coe_mul,div_mul_cancel]
  intro i hi
  rw [siteDiagonal,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_mul_assoc,mul_smul_comm,siteUnit,siteUnit,(hc i j hi _ _).eq]

end
end Entropy
