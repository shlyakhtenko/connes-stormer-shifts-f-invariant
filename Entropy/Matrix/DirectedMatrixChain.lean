import Entropy.Matrix.MatrixChain

namespace Entropy
open Matrix Finset VonNeumannAlgebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [DecidableEq I] (f : Matrix I I ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  {A N : VonNeumannAlgebra H} (hf : representsFactor A f)


open scoped Kronecker
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
  (g : Matrix J J ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : representsFactor N g)
  (j : Matrix (I × J) (I × J) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hj : representsFactor (A ⊔ N) j) (ht : ∀ X Y, j (X ⊗ₖ Y) = f X * g Y)
  (v : H) (hv : ‖v‖ = 1)

variable (h : A ≤ N.commutant)


theorem directed_add_glb {α : Type} [Preorder α] {D : Set α} (hd : DirectedOn (· ≤ ·) D)
    {p q : α → ℝ} {b c : ℝ} (hp : IsGLB (p '' D) b) (hq : IsGLB (q '' D) c)
    (ha : Antitone p) (hb : Antitone q) :
    IsGLB ((fun x => p x + q x) '' D) (b+c) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact add_le_add (hp.1 ⟨_,hx,rfl⟩) (hq.1 ⟨_,hx,rfl⟩)
  intro r hr
  rw [← sub_le_iff_le_add]
  apply hp.2
  rintro _ ⟨x,hx,rfl⟩
  rw [sub_le_comm]
  apply hq.2
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz,h₁,h₂⟩ := hd x hx y hy
  rw [sub_le_iff_le_add']
  exact (hr ⟨z,hz,rfl⟩).trans (add_le_add (ha h₁) (hb h₂))

variable (D : Set (VonNeumannAlgebra H)) (hne : D.Nonempty) (hd : DirectedOn (· ≤ ·) D)

include hne hd hv in
theorem directed_join_glb (X Y : VonNeumannAlgebra H) :
    IsGLB ((fun C => traceConditional f v X (Y ⊔ C)) '' D)
      (traceConditional f v X (Y ⊔ sSup D)) := by
  let E := (fun C => Y ⊔ C) '' D
  have he : E.Nonempty := hne.image _
  have hdir : DirectedOn (· ≤ ·) E := by
    rintro _ ⟨B,hb,rfl⟩ _ ⟨C,hc,rfl⟩
    obtain ⟨L,hl,h₁,h₂⟩ := hd B hb C hc
    exact ⟨_,⟨L,hl,rfl⟩,sup_le_sup le_rfl h₁,sup_le_sup le_rfl h₂⟩
  have hs : sSup E = Y ⊔ sSup D := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨B,hb,rfl⟩
      exact sup_le_sup le_rfl (le_sSup hb)
    · obtain ⟨B,hb⟩ := hne
      apply sup_le
      · exact le_sup_left.trans (le_sSup (show Y ⊔ B ∈ E from ⟨B,hb,rfl⟩))
      · exact sSup_le fun C hc => le_sup_right.trans
          (le_sSup (show Y ⊔ C ∈ E from ⟨C,hc,rfl⟩))
  have hh := directed_conditional f v E he hdir hv X
  rw [hs] at hh
  unfold E at hh
  rw [Set.image_image] at hh
  exact hh

include hf hg hj hv h hne hd in
theorem directed_matrix_chain (hm : ∀ C ∈ D, matrixFactor C)
    (hc : A ⊔ N ≤ (sSup D).commutant) :
    traceConditional j v (A ⊔ N) (sSup D) =
      traceConditional g v N (sSup D) + traceConditional f v A (N ⊔ sSup D) := by
  have h₁ := directed_conditional j v D hne hd hv (A ⊔ N)
  have h₂ := directed_add_glb hd (directed_conditional g v D hne hd hv N)
    (directed_join_glb f v hv D hne hd A N)
    (fun _ _ hle => trace_conditional_anti g v hv N hle)
    (fun _ _ hle => trace_conditional_anti f v hv A (sup_le_sup le_rfl hle))
  refine h₁.unique ?_
  have he : Set.EqOn (traceConditional j v (A ⊔ N))
      (fun C => traceConditional g v N C + traceConditional f v A (N ⊔ C)) D :=
    fun C hC => matrix_chain f hf g hg j hj v hv h C (hm C hC)
      (hc.trans (vn_commute_mono (le_sSup hC)))
  rw [Set.image_congr he]
  exact h₂

end
end Entropy
