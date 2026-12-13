module

public import DoroBackground

/-! A second, direct failure of normality under the inner mapping definition. -/
@[expose] public noncomputable section
namespace Doro
open IsMoufang Equiv
set_option autoImplicit false
set_option maxHeartbeats 800000

lemma commutant_difference (a : V) (w : E) (hw : (a,w) ∈ Commutant (mul a)) :
    j a * (w - 1) = 0 := by
  apply test_comm
  rintro ⟨z,u⟩
  have p := congrArg Prod.snd (hw (z,0))
  have q := congrArg Prod.snd (commutes a (z,0))
  simp only [mul,mul_zero,add_zero,zero_add] at p q
  apply Prod.ext
  · exact add_comm _ _
  · simp only [mul,j_zero,A,B,mul_zero,zero_mul,zero_add,add_zero,one_mul]
    rw [mul_sub,mul_sub (1 + j z * (1 - j a))]
    have d := congrArg₂ (· - ·) p q
    simp only [add_sub_add_right_eq_sub] at d
    unfold A B at d
    rw [d,add_comm]

/-- For every nonzero parameter, the right inner mapping
R_(xy)⁻¹ R_y R_x can move (a,1) outside the commutant. -/
theorem inner_witness (a : V) (ha : a ≠ 0) :
    ∃ g ∈ (loopLaw a).G, g 0 = 0 ∧ (a,(1:E)) ∈ Commutant (mul a) ∧
      g (a,1) ∉ Commutant (mul a) := by
  obtain ⟨x,y,hxy⟩ := triple a ha
  let c : Q := (a,1)
  let X : Q := (x,0)
  let Y : Q := (y,0)
  let W := mul a X Y
  let h := loopLaw a
  let g : h.G := (h.rg W)⁻¹ * (h.rg Y * h.rg X)
  have dg (v : Q) : mul a (g.val v) W = mul a (mul a v X) Y := by
    change h.R W ((h.R W)⁻¹ (mul a (mul a v X) Y)) = _
    rw [Perm.inv_def, Equiv.apply_symm_apply]
  refine ⟨g.val,g.property,?_,commutes a,?_⟩
  · apply (right_bij a W).1
    change mul a (g.val 0) W = mul a 0 W
    rw [dg,neutralL,neutralL]
  · intro bad
    have d := dg c
    change g.val c ∈ Commutant (mul a) at bad
    obtain ⟨b,w,eqg⟩ : ∃ b w, (b,w) = g.val c := ⟨(g.val c).1,(g.val c).2,rfl⟩
    rw [← eqg] at bad d
    have ba : b = a := by
      have u := congrArg Prod.fst d
      simpa only [mul,W,c,add_assoc,add_left_inj] using u
    subst b
    have hw := commutant_difference a w bad
    have dx := defect a c X Y
    rw [← d] at dx
    have eq : A a W.1 * (w-1) = -(j x * j y) := by
      change (mul a (a,w) W).2 - (mul a (a,1) W).2 = _ at dx
      simpa only [mul,delta,c,X,Y,mul_one,mul_zero,add_zero,sub_zero,sqr,
        add_sub_add_right_eq_sub,mul_sub,W] using dx
    have zero : j a * (A a W.1 * (w-1)) = 0 := by
      simp only [A,add_mul,one_mul,mul_assoc,hw,sw a W.1,mul_zero,neg_zero,add_zero,mul_add]
    rw [eq,mul_neg,neg_eq_zero] at zero
    exact hxy zero

theorem infinite_rank (a : V) : ¬ FinitelyGenerated (mul a) 0 := by
  rintro ⟨s,gen⟩
  obtain ⟨S,fin,inc,sub⟩ := locallyFinite a s
  have eq : S = Set.univ := Set.eq_univ_of_forall (gen _ sub inc)
  have inf : Infinite Q := Infinite.of_injective (fun v : V => (v,(0:E)))
    (fun _ _ h => congrArg Prod.fst h)
  exact Set.infinite_univ (eq ▸ fin)

#print axioms inner_witness
#print axioms infinite_rank
end Doro
end
