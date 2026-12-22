import Entropy.Matrix.AbelianInvariant
import Entropy.Matrix.TensorWord
import Entropy.Matrix.TwoSite

namespace Entropy
open Matrix Finset
noncomputable section
variable {ι I : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  {M : AlgebraData} (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M)) (P : OrbitPartition α I)

theorem orbit_total (A : Finset (FreeGroup ι)) :
    ∑ w : Config A I, orbitWord α P A w = 1 := by
  apply word_normalized
  intro g
  change ∑ i, α g (P.atom i) = 1
  rw [← map_sum,P.total,map_one]

theorem orbit_ortho (A : Finset (FreeGroup ι)) (x y : Config A I) :
    orbitWord α P A x * orbitWord α P A y = if x = y then orbitWord α P A y else 0 := by
  let s := orbitSites α P
  have hc : Set.Pairwise (↑A : Set (FreeGroup ι)) (fun i j =>
      Commute (wordEntry s y y i) (wordEntry s x x j)) := by
    intro i hi j hj hne
    simp only [wordEntry,dif_pos (show i ∈ A from hi),dif_pos (show j ∈ A from hj)]
    exact s.comm i j hne _ _ _ _
  unfold orbitWord tensorWord
  rw [← Finset.noncommProd_mul_distrib _ _ _ _ hc]
  split
  next h =>
    subst x
    apply Finset.noncommProd_congr rfl
    intro i hi
    simp only [Pi.mul_apply,wordEntry,dif_pos hi,s,orbitSites,← map_mul,P.ortho,if_true]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_noncommProd_erase A i.property]
    simp only [Pi.mul_apply,wordEntry,dif_pos i.property,s,orbitSites,← map_mul,P.ortho,
      if_neg hi,map_zero,zero_mul]

theorem orbit_adj (A : Finset (FreeGroup ι)) (w : Config A I) :
    star (orbitWord α P A w) = orbitWord α P A w := by
  induction A using Finset.induction_on with
  | empty => simp [orbitWord,tensorWord]
  | @insert g A hg ih =>
    obtain ⟨x,rfl⟩ := (insertConfig hg).surjective w
    unfold orbitWord at *
    rw [word_insert,star_mul,ih]
    change _ * star (α g (P.atom x.1)) = α g (P.atom x.1) * _
    rw [← map_star,P.adj]
    symm
    apply noncommProd_commute
    intro k hk
    rw [wordEntry,dif_pos hk]
    exact P.compatible g k _ _

def orbitBlock (A : Finset (FreeGroup ι)) : LabelPartition (Config A I) M where
  atom := orbitWord α P A
  total := orbit_total α P A
  ortho := orbit_ortho α P A
  adj := orbit_adj α P A

theorem orbit_split {A B C : Finset (FreeGroup ι)} (h : Disjoint A B) (e : A ∪ B = C)
    (x : Config A I) (y : Config B I) :
    orbitWord α P C (mergeConfig h e (x,y)) = orbitWord α P A x * orbitWord α P B y :=
  word_split (orbitSites α P) h e x x y y

theorem orbit_single {A : Finset (FreeGroup ι)} (i j : Config A I) :
    labelChannel (orbitBlock α P A) (single i j 1) = if i = j then orbitWord α P A i else 0 :=
  label_single _ _ _

def orbitChannels : ChannelFamily M (fun A : Finset (FreeGroup ι) => Config A I) where
  ch A := labelChannel (orbitBlock α P A)
  split := mergeConfig
  assoc := merge_assoc
  left := by
    intro A B C h e i j
    refine Eq.trans (b := ∑ k : Config B I, if mergeConfig h e (i,k) = mergeConfig h e (j,k)
        then orbitWord α P C (mergeConfig h e (i,k)) else 0)
      (sum_congr rfl fun k _ => orbit_single α P _ _) ?_
    refine Eq.trans ?_ (orbit_single α P i j).symm
    simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq, and_true,orbit_split]
    split <;> simp [← Finset.mul_sum,orbit_total]
  right := by
    intro A B C h e i j
    refine Eq.trans (b := ∑ k : Config A I, if mergeConfig h e (k,i) = mergeConfig h e (k,j)
        then orbitWord α P C (mergeConfig h e (k,i)) else 0)
      (sum_congr rfl fun k _ => orbit_single α P _ _) ?_
    refine Eq.trans ?_ (orbit_single α P i j).symm
    simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq, true_and,orbit_split]
    split <;> simp [← Finset.sum_mul,orbit_total]

theorem orbit_translates (g : FreeGroup ι) :
    Translates (orbitChannels α P) (Equiv.mulLeft g) (α g) := by
  intro A
  refine ⟨mapConfig (Equiv.mulLeft g) A,fun i j => ?_⟩
  have he (a : FreeGroup ι) (x y : I) :
      (orbitSites α P).unit (Equiv.mulLeft g a) x y = α g ((orbitSites α P).unit a x y) := by
    change α (g*a) (P.atom x) = α g (α a (P.atom x))
    rw [map_mul]; rfl
  refine (orbit_single α P _ _).trans (Eq.trans ?_ (congrArg (α g) (orbit_single α P i j)).symm)
  simp only [Equiv.apply_eq_iff_eq,orbitWord,tensorWord_shift (orbitSites α P) _ _ he,
    apply_ite (α g),map_zero]

end
end Entropy
