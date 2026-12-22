import Entropy.External.GaboriauLyons

namespace Entropy
noncomputable section
variable {G : Type} [Group G] (f : ℕ → G) (i : RankTwo → G) (S : Set G)

def enlargement (n : ℕ) : Set G :=
  {x | ∃ j < n, ∃ t, i t*f j = x}

def stripIndices (j : ℕ) : Set RankTwo :=
  {t | i t*f j ∈ S ∧ i t*f j ∉ enlargement f i j}

theorem enlargement_mono : Monotone (enlargement f i) := by
  rintro n m h x ⟨j,hj,t,e⟩
  exact ⟨j,hj.trans_le h,t,e⟩

theorem enlargement_covers (hi : i 1 = 1) (hf : Function.Surjective f) (x : G) :
    ∃ n, x ∈ enlargement f i n := by
  obtain ⟨j,rfl⟩ := hf x
  exact ⟨j+1,j,Nat.lt_succ_self _,1,by rw [hi,one_mul]⟩

theorem reroot_enlargement (s : RankTwo) (n : ℕ) (x : G) :
    (i s)⁻¹*x ∈ enlargement f (rerootMap s i) n ↔ x ∈ enlargement f i n := by
  constructor
  · rintro ⟨j,hj,t,e⟩
    refine ⟨j,hj,s*t,?_⟩
    unfold rerootMap at e
    rw [mul_assoc] at e
    exact mul_left_cancel e
  · rintro ⟨j,hj,t,rfl⟩
    exact ⟨j,hj,s⁻¹*t,by simp [rerootMap,mul_assoc]⟩

def rerootSet (s : RankTwo) : Set G := {x | i s*x ∈ S}

theorem reroot_indices (s : RankTwo) (j : ℕ) (t : RankTwo) :
    t ∈ stripIndices f (rerootMap s i) (rerootSet i S s) j ↔ s*t ∈ stripIndices f i S j := by
  simp only [stripIndices,Set.mem_setOf_eq,rerootSet]
  rw [show rerootMap s i t*f j = (i s)⁻¹*(i (s*t)*f j) from mul_assoc _ _ _,
    reroot_enlargement,mul_inv_cancel_left]

theorem strip_finite (hi : Function.Injective i)
    (hs : ∀ n, (S ∩ enlargement f i n).Finite) (j : ℕ) :
    (stripIndices f i S j).Finite := by
  have h : Function.Injective (fun t => i t*f j) := fun _ _ e => hi (mul_right_cancel e)
  apply (Set.Finite.preimage (h.injOn) (hs (j+1))).subset
  exact fun t ht => ⟨ht.1,j,Nat.lt_succ_self _,t,rfl⟩

theorem strip_exists (hi : i 1 = 1) (hf : Function.Surjective f)
    (hs : ∀ n, (S ∩ enlargement f i n).Finite) (hS : S.Infinite) (n : ℕ) :
    ∃ j ≥ n, (stripIndices f i S j).Nonempty := by
  classical
  obtain ⟨x,hx,hout⟩ := hS.exists_notMem_finite (hs n)
  have h : ∃ j, ∃ t, i t*f j = x := by
    obtain ⟨_,j,_,t,e⟩ := enlargement_covers f i hi hf x
    exact ⟨j,t,e⟩
  obtain ⟨t,e⟩ := Nat.find_spec h
  refine ⟨Nat.find h,le_of_not_gt (fun hl => hout ⟨hx,_,hl,t,e⟩),t,?_⟩
  change i t*f (Nat.find h) ∈ S ∧ i t*f (Nat.find h) ∉ enlargement f i (Nat.find h)
  rw [e]
  exact ⟨hx,by rintro ⟨k,hk,y,hy⟩; exact Nat.find_min h hk ⟨y,hy⟩⟩

def firstStrip (n : ℕ) : Set RankTwo :=
  {t | ∃ j, n ≤ j ∧ t ∈ stripIndices f i S j ∧
    ∀ k, n ≤ k → k < j → ∀ u, u ∉ stripIndices f i S k}

theorem first_strip_finite (hi : i 1 = 1) (hinj : Function.Injective i)
    (hf : Function.Surjective f) (hs : ∀ n, (S ∩ enlargement f i n).Finite)
    (hS : S.Infinite) (n : ℕ) : (firstStrip f i S n).Finite ∧ (firstStrip f i S n).Nonempty := by
  classical
  have h := strip_exists f i S hi hf hs hS n
  obtain ⟨hn,t,ht⟩ := Nat.find_spec h
  constructor
  · apply (strip_finite f i S hinj hs (Nat.find h)).subset
    rintro u ⟨j,hj,hu,he⟩
    have e : j = Nat.find h := le_antisymm (le_of_not_gt (fun hl => he _ hn hl t ht))
      (Nat.find_min' h ⟨hj,u,hu⟩)
    exact e ▸ hu
  · exact ⟨t,_,hn,ht,fun k hk hl u hu => Nat.find_min h hl ⟨hk,u,hu⟩⟩

theorem first_strip_reroot (s : RankTwo) (n : ℕ) :
    firstStrip f (rerootMap s i) (rerootSet i S s) n =
      (fun t => s*t) ⁻¹' firstStrip f i S n := by
  ext t
  simp only [firstStrip,Set.mem_setOf_eq,Set.mem_preimage,reroot_indices]
  constructor
  · rintro ⟨j,hj,ht,h⟩
    refine ⟨j,hj,ht,fun k hk hl u => ?_⟩
    simpa using h k hk hl (s⁻¹*u)
  · rintro ⟨j,hj,ht,h⟩
    exact ⟨j,hj,ht,fun k hk hl u => h k hk hl (s*u)⟩

theorem first_strip_tail (n : ℕ) (T : Set G)
    (h : ∀ x ∉ enlargement f i n, x ∈ S ↔ x ∈ T) :
    firstStrip f i S n = firstStrip f i T n := by
  have e (j) (hj : n ≤ j) : stripIndices f i S j = stripIndices f i T j := by
    ext t
    simp only [stripIndices,Set.mem_setOf_eq]
    exact and_congr_left fun ht => h _ (fun hx => ht (enlargement_mono f i hj hx))
  ext t
  simp only [firstStrip,Set.mem_setOf_eq]
  exact exists_congr fun j => and_congr_right fun hj =>
    and_congr (by rw [e j hj]) (forall_congr' fun k => forall_congr' fun hk => by rw [e k hk])

variable [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

theorem measurable_enlargement (n : ℕ) : Measurable (fun i => enlargement f i n) := by
  apply measurable_set_iff.mpr
  intro x
  change Measurable (fun i : RankTwo → G => ∃ j < n, ∃ t, i t*f j = x)
  exact Measurable.exists fun j => measurable_const.and (Measurable.exists fun t =>
    ((measurable_of_countable (fun y => y*f j)).comp (measurable_pi_apply t)).eq_const x)

theorem measurable_strip (j : ℕ) :
    Measurable (fun w : (RankTwo → G) × Set G => stripIndices f w.1 w.2 j) := by
  apply measurable_set_iff.mpr
  intro t
  let a := fun w : (RankTwo → G) × Set G => w.1 t*f j
  have ha : Measurable a := (measurable_of_countable (fun y => y*f j)).comp
    ((measurable_pi_apply t).comp measurable_fst)
  have eval (b : ((RankTwo → G) × Set G) → Set G) (hb : Measurable b) :
      Measurable (fun w => a w ∈ b w) := by
    have e : (fun w => a w ∈ b w) = fun w => ∃ x, a w = x ∧ x ∈ b w := by
      funext w; simp
    rw [e]
    exact Measurable.exists fun x => (ha.eq_const x).and ((measurable_set_mem x).comp hb)
  exact (eval _ measurable_snd).and
    (eval _ ((measurable_enlargement f j).comp measurable_fst)).not

theorem measurable_first_strip (n : ℕ) :
    Measurable (fun w : (RankTwo → G) × Set G => firstStrip f w.1 w.2 n) := by
  apply measurable_set_iff.mpr
  intro t
  have h j u := (measurable_set_mem u).comp (measurable_strip f j)
  exact Measurable.exists fun j => measurable_const.and ((h j t).and
    (Measurable.forall fun k => measurable_const.imp (measurable_const.imp
      (Measurable.forall fun u => (h k u).not))))

end
end Entropy
