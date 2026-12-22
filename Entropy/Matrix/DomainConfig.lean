import Entropy.Matrix.DomainLabels
import Entropy.Matrix.DomainExtension
import Entropy.Matrix.DomainBlock
namespace Entropy
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {G I J K : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {M : AlgebraData}

def domainConfig (I J : Type) (A : Finset G) : Config A (I × J) ≃ (Config A I × Config A J) where
  toFun x := (fun a => (x a).1,fun a => (x a).2)
  invFun x a := (x.1 a,x.2 a)
  left_inv _ := rfl
  right_inv _ := rfl

theorem domain_config_merge {A B C : Finset G} (h : Disjoint A B) (d : A ∪ B = C)
    (a : Config A (I × J)) (b : Config B (I × J)) :
    domainConfig I J C (mergeConfig h d (a,b)) =
      (mergeConfig h d ((domainConfig I J A a).1,(domainConfig I J B b).1),
       mergeConfig h d ((domainConfig I J A a).2,(domainConfig I J B b).2)) := by
  apply Prod.ext <;> funext k <;> simp only [domainConfig,mergeConfig,Equiv.coe_fn_mk] <;>
    split <;> rfl

theorem domain_config_shift (f : G ≃ G) (A : Finset G) (a : Config A (I × J)) :
    domainConfig I J _ (mapConfig f A a) =
      (mapConfig f A (domainConfig I J A a).1,mapConfig f A (domainConfig I J A a).2) := rfl

theorem domain_product_block (u : Channel (fullMatrix I) M) (p : LabelPartition J M)
    (w : Channel (fullMatrix (I × J)) M)
    (hw : ∀ a b, w (single a b 1) = u (single a.1 b.1 1) * labelChannel p (single a.2 b.2 1))
    (hp : ∀ j (x : M), p.atom j * x = x * p.atom j)
    (r : I → K) (h : DomainBlock (fun i j => u (single i j 1)) r) :
    DomainBlock (fun i j => w (single i j 1)) (fun x => (r x.1,x.2)) := by
  constructor
  · intro i j
    rw [← channel_star,star_eq_conjTranspose,conjTranspose_single,star_one]
  · rintro ⟨i,a⟩ ⟨j,b⟩ hij
    rw [hw,label_single]
    by_cases he : a = b
    · rw [h.van i j (fun hh => hij (Prod.ext hh he)),zero_mul]
    rw [if_neg he,mul_zero]
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ ⟨l,d⟩ hij hkl
  simp only [Prod.mk.injEq] at hij hkl
  obtain ⟨hij,rfl⟩ := hij
  obtain ⟨hkl,rfl⟩ := hkl
  simp only [hw,Prod.mk.injEq]
  rw [label_single p a a,label_single p c c,label_single p a c,if_pos rfl,if_pos rfl]
  rw [mul_assoc,← mul_assoc (p.atom a),hp,mul_assoc (u (single k l 1)),p.ortho,
    ← mul_assoc,h.mul i j k l hij hkl]
  by_cases ha : a = c <;> by_cases hj : j = k <;> simp [ha,hj]

variable {ι : Type} [DecidableEq ι] (i : ι) (α : FreeGroup ι →* (M ≃⋆ₐ[ℂ] M))
  (y : ChannelFamily M (fun A : Finset (FreeGroup ι) => Config A I))

def domainY : ChannelFamily (domainBase M) (fun A : Finset (FreeGroup ι) => Config A I) where
  ch A := (homChannel (A := M) (B := domainBase M) (domainConst M)).comp (y.ch A)
  split := y.split
  assoc := y.assoc
  left := by
    intro A B C h e i j
    have hh := congrArg (domainConst M) (y.left h e i j)
    rw [map_sum] at hh
    exact hh
  right := by
    intro A B C h e i j
    have hh := congrArg (domainConst M) (y.right h e i j)
    rw [map_sum] at hh
    exact hh

abbrev domainZ := orbitChannels (domainShift i α) (domainBits i α)

def domainConfigCovariant [Group G] (β : G →* (M ≃⋆ₐ[ℂ] M))
    (u : ChannelFamily M (fun A : Finset G => Config A I)) : Prop :=
  (∀ {A B C} (h : Disjoint A B) (e : A ∪ B = C), u.split h e = mergeConfig h e) ∧
  ∀ g A a b, let f := Equiv.mulLeft g
    u.ch (A.map f.toEmbedding) (single (mapConfig f A a) (mapConfig f A b) 1) =
      β g (u.ch A (single a b 1))

theorem domain_y_covariant (h : domainConfigCovariant α y) :
    domainConfigCovariant (domainShift i α) (domainY y) := by
  refine ⟨h.1,?_⟩
  intro g A a b
  exact congrArg (domainConst M) (h.2 g A a b)

theorem domain_z_covariant : domainConfigCovariant (domainShift i α) (domainZ i α) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro g A a b
  let β := domainShift i α
  let P := domainBits i α
  have he (k : FreeGroup ι) (x y : Bool) :
      (orbitSites β P).unit (Equiv.mulLeft g k) x y = β g ((orbitSites β P).unit k x y) := by
    change β (g*k) (P.atom x) = β g (β k (P.atom x))
    rw [map_mul]; rfl
  refine (orbit_single β P _ _).trans (Eq.trans ?_ (congrArg (β g) (orbit_single β P a b)).symm)
  simp only [Equiv.apply_eq_iff_eq,orbitWord,tensorWord_shift (orbitSites β P) _ _ he,
    apply_ite (β g),map_zero]
end
end Entropy
