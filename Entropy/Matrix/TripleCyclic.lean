import Entropy.Matrix.TripleAction
import Entropy.Matrix.FiniteRowsOrbit

namespace Entropy
open WithLp VonNeumannAlgebra
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance] vpGroup vpSpace
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (B : VonNeumannAlgebra H) (ψ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "E" => WithLp 2 (H × ψ.GNS)
variable (φ : (vnData B).carrier →ₚ[ℂ] ℂ)
local notation "G" => WithLp 2 (H × φ.GNS)
local notation "T" => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)
variable (v : H)
local notation "Ω₁" => cyclicVector (M := vnData B) ψ
local notation "Ω₂" => cyclicVector (M := vnData B) φ
local notation "D" => tripleAlgebra B ψ φ

def tripleVector : PiLp 2 (fun _ : Fin 3 => WithLp 2 (WithLp 2 (H × ψ.GNS) × φ.GNS)) :=
  toLp 2 ![toLp 2 (toLp 2 (v,0),0),toLp 2 (toLp 2 (0,Ω₁),0),toLp 2 (toLp 2 (0,0),Ω₂)]
local notation "η" => tripleVector B ψ φ v

theorem triple_eval (a b c : vnData B) :
    tripleAction B ψ φ a (η 0) + tripleAction B ψ φ b (η 1) + tripleAction B ψ φ c (η 2) =
      toLp 2 (toLp 2 (a.val v,ψ.gnsStarAlgHom b Ω₁),φ.gnsStarAlgHom c Ω₂) := by
  change toLp 2 (toLp 2 (a.val v,ψ.gnsStarAlgHom a 0),φ.gnsStarAlgHom a 0) +
    toLp 2 (toLp 2 (b.val 0,ψ.gnsStarAlgHom b Ω₁),φ.gnsStarAlgHom b 0) +
    toLp 2 (toLp 2 (c.val 0,ψ.gnsStarAlgHom c 0),φ.gnsStarAlgHom c Ω₂) = _
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply WithLp.ofLp_injective
    simp
  · simp

theorem triple_cyclic (hc : DenseRange (fun a : B.toStarSubalgebra => a.val v)) :
    DenseRange (fun X : (finiteRows D (Fin 3)).toStarSubalgebra => X.val η) := by
  apply finite_rows_cyclic
  let S := Set.range (fun a : Fin 3 → (D).toStarSubalgebra => ∑ i, (a i).val (η i))
  let L : (H × ψ.GNS) × φ.GNS → T := fun x => toLp 2 (toLp 2 x.1,x.2)
  have hd := (hc.prodMap (cyclic_dense (M := vnData B) ψ)).prodMap (cyclic_dense (M := vnData B) φ)
  intro x
  refine hd.induction_on (p := fun y => L y ∈ closure S) (x.ofLp.1.ofLp,x.ofLp.2)
    (isClosed_closure.preimage (show Continuous L by unfold L; fun_prop)) ?_
  rintro ⟨⟨a,b⟩,c⟩
  apply subset_closure
  let f : vnData B → (D).toStarSubalgebra := fun z => ⟨_,triple_action_mem B ψ φ z⟩
  refine ⟨![f a,f b,f c],?_⟩
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc]
  exact triple_eval B ψ φ v a b c
end
end Entropy
