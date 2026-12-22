import Entropy.Matrix.MaximalLink
import Entropy.Matrix.FactorLink

namespace Entropy
open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) {p q : H →L[ℂ] H}

theorem enlarge_link {a b : H →L[ℂ] H}
    (ha : a*(star a*a) = a) (hb : b*(star b*b) = b)
    (hz : b*star a = 0) (hw : star a*b = 0) :
    (a+b)*(star (a+b)*(a+b)) = a+b ∧ linkExtends a (a+b) ∧
      (linkExtends (a+b) a → b = 0) := by
  have hz' : a*star b = 0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hz
  have hw' : star b*a = 0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hw
  refine ⟨?_,?_,?_⟩
  · rw [star_add,add_mul (star a),mul_add (star a),mul_add (star b),hw,hw',add_zero,zero_add,add_mul,
      mul_add,mul_add,ha,hb,← mul_assoc a (star b),← mul_assoc b (star a),
      hz,hz',zero_mul,zero_mul,add_zero,zero_add]
  · intro u v hu hv
    rw [add_mul,star_add,add_mul,hu,hv]
    have h₁ : b*u = 0 := by rw [← hv,← mul_assoc,hz,zero_mul]
    have h₂ : star b*v = 0 := by rw [← hu,← mul_assoc,hw',zero_mul]
    rw [h₁,h₂,add_zero,add_zero]
    exact ⟨rfl,rfl⟩
  intro h
  have he := (h (star b*b) b (by rw [add_mul,hb,← mul_assoc,hz',zero_mul,zero_add])
    (by rw [star_add,add_mul,hw,zero_add])).1
  rw [← mul_assoc,hz',zero_mul] at he
  exact he.symm

theorem link_residual {a : H →L[ℂ] H} (ha : a*(star a*a) = a)
    (hp : a*p = a) (ps : star p = p) (pp : p*p = p) :
    let r := p-star a*a
    star r = r ∧ r*r = r ∧ r*star a = 0 ∧ r*p = r := by
  have he := congrArg star hp
  rw [star_mul,ps] at he
  have hs := congrArg star ha
  rw [star_mul,star_mul,star_star] at hs
  have h₁ : p*(star a*a) = star a*a := by rw [← mul_assoc,he]
  have h₂ : (star a*a)*p = star a*a := by rw [mul_assoc,hp]
  have h₃ : (star a*a)*(star a*a) = star a*a := by rw [mul_assoc,ha]
  simp only [star_sub,star_mul,star_star,ps,sub_mul,mul_sub,pp,h₁,h₂,h₃,
    he,hs,sub_self,sub_zero,and_self]

theorem compare_projections
    (hf : ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : p ∈ M) (hq : q ∈ M)
    (ps : star p = p) (qs : star q = q) (pp : p*p = p) (qq : q*q = q) :
    ∃ a ∈ M, a*(star a*a) = a ∧ a*p = a ∧ q*a = a ∧
      (star a*a = p ∨ a*star a = q) := by
  obtain ⟨a,hm,ha,hr,hl,hmax⟩ := maximal_link M p q
  refine ⟨a,hm,ha,hr,hl,?_⟩
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := link_residual ha hr ps pp
  have hl' := congrArg star hl
  rw [star_mul,qs] at hl'
  have ha' := congrArg star ha
  rw [star_mul,star_mul,star_star,mul_assoc] at ha'
  have hs := link_residual (a := star a) (by rw [star_star]; exact ha') hl' qs qq
  simp only [star_star] at hs
  obtain ⟨k₁,k₂,k₃,k₄⟩ := hs
  have hm' := M.toStarSubalgebra.star_mem' hm
  obtain ⟨b,hb,hn,hi,hr',hl''⟩ := factor_link M hf
    (M.sub_mem hp (M.mul_mem hm' hm)) (M.sub_mem hq (M.mul_mem hm hm'))
    (sub_ne_zero.mpr h.1.symm) (sub_ne_zero.mpr h.2.symm) h₁ k₁ h₂ k₂
  have h₅ : b*star a = 0 := by rw [← hr',mul_assoc,h₃,mul_zero]
  have h₆ : star a*b = 0 := by
    have he := congrArg star k₃
    rw [star_mul,k₁,star_zero] at he
    rw [← hl'',← mul_assoc,he,zero_mul]
  have hb₁ : b*p = b := by rw [← hr',mul_assoc,h₄]
  have hb₂ : q*b = b := by
    have he := congrArg star k₄
    rw [star_mul,k₁,qs] at he
    rw [← hl'',← mul_assoc,he]
  obtain ⟨hadd,hup,hne⟩ := enlarge_link ha hi h₅ h₆
  exact hn (hne (hmax _ (M.add_mem hm hb) hadd (by rw [add_mul,hr,hb₁])
    (by rw [mul_add,hl,hb₂]) hup))

end
end Entropy
