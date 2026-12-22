import Entropy.Matrix.TransportMarginal
import Entropy.Matrix.MatrixMarginal

namespace Entropy
open Matrix MulOpposite Filter Topology
open scoped Kronecker InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {I J G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq G]
  {A B M D : AlgebraData}

theorem tensor_test_chart [Group G] [Nontrivial A] (S : TensorSystem G A)
    (b : Matrix I I ℂ ≃⋆ₐ[ℂ] S.base) (u : Channel A D)
    (z : ChannelFamily D (fun U : Finset G => Config U I))
    (hz : ∀ U i k, z.ch U (single i k 1) =
      u (tensorWord (localUnits S.site S.commute (baseHom S b)) i k)) (U : Finset G) :
    ∃ j : Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A,
      j.range = (S.incl U).range ∧ ∀ X, z.ch U X = u (j X) := by
  obtain ⟨w,hw⟩ := full_block_equiv S b U
  let j := (S.incl U).comp (StarAlgHomClass.toStarAlgHom (R := ℂ) w)
  refine ⟨j,?_,?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨w x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := w.surjective x
      exact ⟨y,rfl⟩
  · intro X
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | h_std_basis i k t =>
      have he : single i k t = t • single i k (1 : ℂ) := by
        rw [Matrix.smul_single,smul_eq_mul,mul_one]
      rw [he,map_smul,map_smul,map_smul]
      exact congrArg (t • ·) ((hz U i k).trans (congrArg u (hw i k).symm))

variable {H L Z Z' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup Z'] [InnerProductSpace ℂ Z']
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : (oppositeData B).carrier →⋆ₐ[ℂ] (L →L[ℂ] L)}
  {ξ : H} {η : L} {u : Channel A D} {v : Channel B M}
  {p : VectorPairing D Z} {q : VectorPairing M Z'}
  {w : I → ℝ} {t : J → ℝ}
  {z : ChannelFamily D (fun U : Finset G => Config U I)}
  {r : ChannelFamily M (fun U : Finset G => Config U J)}

theorem coupling_block_entropies (a : LocalEntropyLaw p w z) (b : LocalEntropyLaw q t r)
    (μ : D → ℂ) (τ : M → ℂ)
    (hp : ∀ x y, p.form x y = μ (x*y)) (hq : ∀ x y, q.form x y = τ (x*y))
    (θ : D ≃⋆ₐ[ℂ] M) (ht : ∀ x, τ (θ x) = μ x)
    (j : ∀ U, Matrix (Config U I) (Config U I) ℂ →⋆ₐ[ℂ] A)
    (k : ∀ U, Matrix (Config U J) (Config U J) ℂ →⋆ₐ[ℂ] B)
    (hj : ∀ U X, z.ch U X = u (j U X)) (hk : ∀ U Y, r.ch U Y = v (k U Y))
    (X : NormalRealization π (couplingLeftHom q (transportChannel θ u) v) ξ
      (couplingVector q (transportChannel θ u) v))
    (Y : NormalRealization σ (couplingRightHom q (transportChannel θ u) v) η
      (couplingVector q (transportChannel θ u) v)) (U : Finset G) :
    let Ω := couplingVector q (transportChannel θ u) v
    let d := fun V W => jointDensity q (transportChannel θ (z.ch V)) (r.ch W)
    (∀ V W E S, ((d V W).matrix * (E ⊗ₖ Sᵀ)).trace =
      ⟪Ω,X.act (normalInclusion π (j V E)) (Y.act (normalInclusion σ (op (k W S))) Ω)⟫_ℂ) ∧
    Tendsto (fun V => vonEntropy (d U V) - size V * spectralSum t) atTop
      (𝓝 (-size U * spectralSum w + eigenEntropy w U)) ∧
    Tendsto (fun V => vonEntropy (d V U) - size V * spectralSum w) atTop
      (𝓝 (-size U * spectralSum t + eigenEntropy t U)) := by
  intro Ω d
  refine ⟨?_,(trace_coupling_limits a b μ τ hp hq θ ht U).2⟩
  intro V W E F
  unfold d Ω
  rw [pairing_trace,X.local_eq,Y.local_eq,hk]
  refine Eq.trans ?_ (coupling_coefficient q (transportChannel θ u) v (j V E) (k W F)).symm
  change q.form (θ (z.ch V E)) (v (k W F)) = _
  rw [hj]
  rfl

end
end Entropy
