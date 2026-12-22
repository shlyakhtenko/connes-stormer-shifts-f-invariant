import Entropy.Matrix.FiniteGNSColumns
import Entropy.Matrix.RelativeLogColumn
import Entropy.Matrix.TwoRows

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
local notation "Ω" => cyclicVector (M := vnData B) ψ

def pairAction (a : vnData B) : E →L[ℂ] E :=
  (prodContinuousLinearEquiv 2 ℂ H ψ.GNS).symm.toContinuousLinearMap.comp
    ((a.val.comp (fstL 2 ℂ H ψ.GNS)).prod ((ψ.gnsStarAlgHom a).comp (sndL 2 ℂ H ψ.GNS)))

theorem pair_action_star (a : vnData B) :
    star (pairAction B ψ a) = pairAction B ψ (star a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    prod_inner_apply,prod_inner_apply]
  change ⟪x.ofLp.1,a.val y.ofLp.1⟫_ℂ + ⟪x.ofLp.2,ψ.gnsStarAlgHom a y.ofLp.2⟫_ℂ =
    ⟪star a.val x.ofLp.1,y.ofLp.1⟫_ℂ + ⟪ψ.gnsStarAlgHom (star a) x.ofLp.2,y.ofLp.2⟫_ℂ
  rw [map_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

def pairAlgebra := generatedVN (Set.range (pairAction B ψ))

theorem pair_action_mem (a : vnData B) : pairAction B ψ a ∈ pairAlgebra B ψ :=
  subset_generatedVN _ (Set.mem_range_self a)

theorem pair_commutes {X : E →L[ℂ] E} (hx : X ∈ pairAlgebra B ψ) (L : E →L[ℂ] E)
    (hl : ∀ a, pairAction B ψ a * L = L * pairAction B ψ a) : L * X = X * L := by
  apply mem_commutant_iff.mp hx
  change L ∈ StarSubalgebra.centralizer ℂ (Set.range (pairAction B ψ))
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨a,rfl⟩
  exact ⟨hl a,by rw [pair_action_star]; exact hl _⟩

def pairCompression (X : E →L[ℂ] E) : H →L[ℂ] H :=
  (fstL 2 ℂ H ψ.GNS).comp (X.comp firstColumn)

theorem pair_compress_test {X : E →L[ℂ] E} (hx : X ∈ pairAlgebra B ψ) (L : E →L[ℂ] H)
    (hl : ∀ (a : vnData B) z, a.val (L z) = L (pairAction B ψ a z)) (z : E) :
    L (X z) = pairCompression B ψ X (L z) := by
  have h := pair_commutes B ψ hx (firstColumn.comp L) (by
    intro a
    apply ContinuousLinearMap.ext
    intro u
    change toLp 2 (a.val (L u), ψ.gnsStarAlgHom a 0) = toLp 2 (L (pairAction B ψ a u),0)
    rw [map_zero,hl])
  exact congrArg (fun A : E →L[ℂ] E => (A z).ofLp.1) h

theorem pair_compression_mem {X : E →L[ℂ] E} (hx : X ∈ pairAlgebra B ψ) :
    pairCompression B ψ X ∈ B := by
  apply (commutant_commutant B).le
  apply mem_commutant_iff.mpr
  intro b hb
  apply ContinuousLinearMap.ext
  intro x
  exact pair_compress_test B ψ hx (b.comp (fstL 2 ℂ H ψ.GNS))
    (fun a z => DFunLike.congr_fun (mem_commutant_iff.mp hb a.val a.property) z.ofLp.1)
    (firstColumn x)

theorem pair_action_surjective [Fintype ι] (w : ι → H)
    (hw : ∀ a : vnData B, ψ a = ∑ i, ⟪w i,a.val (w i)⟫_ℂ)
    {X : E →L[ℂ] E} (hx : X ∈ pairAlgebra B ψ) :
    ∃ a : vnData B, X = pairAction B ψ a := by
  let a : vnData B := ⟨pairCompression B ψ X,pair_compression_mem B ψ hx⟩
  obtain ⟨T,hn,ht⟩ := finite_gns_columns B ψ w hw
  have he (b : vnData B) (i : ι) (y : ψ.GNS) :
      b.val (T y i) = T (ψ.gnsStarAlgHom b y) i := by
    refine (cyclic_dense (M := vnData B) ψ).induction_on
      (p := fun u => b.val (T u i) = T (ψ.gnsStarAlgHom b u) i) y
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro c
    rw [ht, ← ContinuousLinearMap.mul_apply (ψ.gnsStarAlgHom b), ← map_mul,ht]
    rfl
  refine ⟨a,?_⟩
  apply ContinuousLinearMap.ext
  intro z
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact pair_compress_test B ψ hx (fstL 2 ℂ H ψ.GNS) (fun _ _ => rfl) z
  change (X z).ofLp.2 = ψ.gnsStarAlgHom a z.ofLp.2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hn,map_sub,sub_eq_zero.mpr (show T (X z).ofLp.2 = T (ψ.gnsStarAlgHom a z.ofLp.2) from by
    ext i
    rw [← he]
    exact pair_compress_test B ψ hx ((PiLp.proj 2 _ i).comp (T.comp (sndL 2 ℂ H ψ.GNS)))
      (fun b u => he b i u.ofLp.2) z), norm_zero]
end
end Entropy
