import Entropy.Matrix.VacuumCompression
import Entropy.Matrix.TensorGram

namespace Entropy
open UniformSpace VonNeumannAlgebra
open scoped InnerProductSpace TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def orbitVector (A : VonNeumannAlgebra H) (Ω : H) (a : A.toStarSubalgebra) : vectorOrbit A Ω :=
  ⟨a.val Ω,Submodule.le_topologicalClosure _ ⟨a,rfl⟩⟩

theorem orbitVector_dense (A : VonNeumannAlgebra H) (Ω : H) : DenseRange (orbitVector A Ω) := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  have hx : x.val ∈ closure (Set.range (fun a : A.toStarSubalgebra => a.val Ω)) := x.property
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨a,ha⟩

abbrev orbitTensor (A N : VonNeumannAlgebra H) (Ω : H) :=
  Completion ((vectorOrbit A Ω) ⊗[ℂ] (vectorOrbit N Ω))

variable {G : Type} [DecidableEq G] (W : G → VonNeumannAlgebra H) (Ω : H) (V : Set G)
  (N : VonNeumannAlgebra H) (p : Set G → H →L[ℂ] H)

theorem multiplicity_unitary
    (hs : ∀ x y, x ≠ y → W x ≤ (W y).commutant) (hp : LocalProjection p)
    (h : SiteMotions W Ω V N p) (hΩ : ‖Ω‖ = 1) (hV : V.Infinite)
    (hn : N ≤ (sitesJoin W V).commutant)
    (hd : DenseRange (fun a : (N ⊔ sitesJoin W V).toStarSubalgebra => a.val Ω)) :
    ∃ U : orbitTensor (sitesJoin W V) N Ω ≃ₗᵢ[ℂ] H,
      ∀ (u : vectorOrbit (sitesJoin W V) Ω) (q : N.toStarSubalgebra),
        U ↑(u ⊗ₜ[ℂ] orbitVector N Ω q) = q.val u.val := by
  let A := sitesJoin W V
  let y := fun i : A.toStarSubalgebra × N.toStarSubalgebra => i.2.val (i.1.val Ω)
  have hy : Dense (Submodule.span ℂ (Set.range y) : Set H) := by
    apply (centered_dense W Ω V N hΩ hs hn hd).mono
    apply Submodule.span_mono
    rintro _ ⟨F,hF,b,hb,q,hq,rfl⟩
    exact ⟨(⟨b,sitesJoin_mono W hF (centered_inside W Ω hb)⟩,⟨q,hq⟩),rfl⟩
  exact tensor_gram_unitary (orbitVector A Ω) (orbitVector N Ω)
    (fun q u => q.val u.val) (orbitVector_dense A Ω) (orbitVector_dense N Ω)
    (fun q => q.val.continuous.comp continuous_subtype_val) hy
    (fun i k j l => multiplicity_gram W Ω V N p hs hp h hΩ hV i.property k.property
      j.property l.property hn)

end
end Entropy
