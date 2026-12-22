import Entropy.Matrix.CoupledContractions
import Entropy.Matrix.VectorPreimage
import Entropy.Matrix.LocalEigen
import Entropy.Matrix.BlockJoins
import Entropy.Tree.CompatibleSites

namespace Entropy
open VonNeumannAlgebra Filter Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (M : VonNeumannAlgebra H) (ξ : H) (N : VonNeumannAlgebra K) (η : K)
  (θ : (stateCentralizer M ξ).toStarSubalgebra ≃⋆ₐ[ℂ] (stateCentralizer N η).toStarSubalgebra)

theorem pullback_exhaustion (hφ : ∀ a, vecForm η (θ a).val = vecForm ξ a.val)
    (hd : oppositeCyclic N η) (D : ℕ → VonNeumannAlgebra K) (hm : Monotone D)
    (ha : ∀ x ∈ stateCentralizer N η, ∀ ε : ℝ, 0 < ε →
      ∃ n, ∃ y ∈ D n, y ∈ stateCentralizer N η ∧ ‖(x-y) η‖ < ε) :
    ∃ B : ℕ → VonNeumannAlgebra H, (∀ n, B n ≤ stateCentralizer M ξ) ∧ Monotone B ∧
      (∀ n, ∀ a : (stateCentralizer M ξ).toStarSubalgebra, a.val ∈ B n ↔ (θ a).val ∈ D n) ∧
      ∀ u ∈ stateCentralizer M ξ, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ B n, ‖(u-a) ξ‖ < ε := by
  let π := (stateCentralizer N η).toStarSubalgebra.subtype.comp
    (StarAlgHomClass.toStarAlgHom (R := ℂ) θ)
  choose B hb he using fun n => vector_preimage (stateCentralizer M ξ) ξ N
    (stateCentralizer N η ⊓ D n) η π (fun a => (θ a).property) hφ hd inf_le_left
  have iffB (n) (a : (stateCentralizer M ξ).toStarSubalgebra) :
      a.val ∈ B n ↔ (θ a).val ∈ D n := by
    rw [he]
    exact ⟨fun h => (show stateCentralizer N η ⊓ D n ≤ D n from inf_le_right) h,
      fun h => vn_inf_mem (θ a).property h⟩
  refine ⟨B,hb,?_,iffB,?_⟩
  · intro m n h x hx
    let a : (stateCentralizer M ξ).toStarSubalgebra := ⟨x,hb m hx⟩
    exact (iffB n a).mpr (hm h ((iffB m a).mp hx))
  intro u hu ε hε
  let c : (stateCentralizer M ξ).toStarSubalgebra := ⟨u,hu⟩
  obtain ⟨n,y,hy,hc,h⟩ := ha _ (θ c).property ε hε
  let a := θ.symm ⟨y,hc⟩
  have e : (θ a).val = y := by unfold a; rw [θ.apply_symm_apply]
  refine ⟨n,a.val,(iffB n a).mpr (e.symm ▸ hy),?_⟩
  have k := coupled_orbit_norm (stateCentralizer M ξ) ξ π η hφ (c-a)
  change ‖(θ (c-a)).val η‖ = ‖(u-a.val) ξ‖ at k
  rw [map_sub] at k
  rw [← k]
  change ‖((θ c).val - (θ a).val) η‖ < ε
  rwa [e]

variable {G I : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {T : AlgebraData} (S : TensorSystem G T) (π : T →⋆ₐ[ℂ] (K →L[ℂ] K))

theorem local_central_exhaustion (f : ℕ → G) (hf : Function.Surjective f) (q : I → ℝ)
    (j : ∀ A : Finset G, Matrix (Config A I) (Config A I) ℂ →⋆ₐ[ℂ] T)
    (hj : ∀ A, (j A).range = (S.incl A).range)
    (he : ∀ A i k, stateEigen (normalClosure π) η ((blockWeight q i / blockWeight q k)^2)
      (π (j A (single i k 1))))
    (hd : Dense (⋃ A, Set.range (j A))) (hg : DenseRange (fun a => π a η))
    (x : K →L[ℂ] K) (hx : x ∈ stateCentralizer (normalClosure π) η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∃ y ∈ sitesJoin (leftSites S π) (initialSites f n),
      y ∈ stateCentralizer (normalClosure π) η ∧ ‖(x-y) η‖ < ε := by
  obtain ⟨A,Y,hy,h⟩ := local_eigen_dense π η q j he hd hg ((central_as_eigen _ _).mp hx) hε
  have ha : j A Y ∈ (S.incl A).range := by rw [← hj]; exact ⟨Y,rfl⟩
  obtain ⟨b,hb⟩ := ha
  have hn : ∀ᶠ n in atTop, ∀ a ∈ A, a ∈ initialSites f n := by
    apply A.eventually_all.mpr
    intro a _
    obtain ⟨k,rfl⟩ := hf a
    filter_upwards [eventually_gt_atTop k] with n hn
    exact ⟨k,Finset.mem_range.mpr hn,rfl⟩
  obtain ⟨n,hn⟩ := hn.exists
  refine ⟨n,π (j A Y),?_,(central_as_eigen _ _).mpr hy,h⟩
  rw [← hb]
  exact sitesJoin_mono _ (show (↑A : Set G) ⊆ initialSites f n from fun a => hn a)
    (incl_mem_join S π A b)

end
end Entropy
