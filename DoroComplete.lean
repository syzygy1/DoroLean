module

public import Nagy
/-!
# Unconditional consequences for the commutant

All exponent-three images needed here are finitely generated or finite.
The multiplication-group result in Nagy.lean supplies the whole input at once.
-/
@[expose] public noncomputable section
namespace Doro
open IsMoufang Subgroup Equiv
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {T : Type} {m : T → T → T} {e : T}

theorem order_dvd_mlt (h : IsMoufang m e) : Nat.card T ∣ Nat.card h.G := by
  let H := {g : h.G // g.val e=e}
  let f (z : T × H) : h.G := h.lg z.1 * z.2.val
  have act (z : T × H) : (f z).val e = z.1 := by
    change m z.1 (z.2.val.val e) = _
    rw [z.2.property,h.unitR]
  have bi : Function.Bijective f := by
    constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ eq
      have xy : x=y := (act _).symm.trans ((congrArg (fun g : h.G => g.val e) eq).trans (act _))
      subst y
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
    · intro g
      let x := g.val e
      have d : ((h.lg x)⁻¹*g : h.G).val e=e := by
        change (h.L x)⁻¹ (g.val e)=e
        apply (h.L x).injective
        rw [Perm.inv_def, Equiv.apply_symm_apply,h.lapp,h.unitR]
      exact ⟨(x,⟨_,d⟩),mul_inv_cancel_left _ _⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bi),Nat.card_prod]
  exact dvd_mul_right _ _

theorem order_three (h : IsMoufang m e) (fg : FinitelyGenerated m e)
    (cube : ∀ x, third m x=e) : ∃ k : ℕ, Nat.card T = 3^k := by
  obtain ⟨k,hk⟩ := nagy_mlt h fg cube
  exact index_of_dvd ((order_dvd_mlt h).trans (dvd_of_eq hk))

theorem order_input : OrderInput :=
  fun _ _ _ h _ cube => order_three h (finite_fg _ _) cube

/-- Quotient by the intersection of the kernel congruences of all surjections
onto Moufang loops satisfying the cube identity. This realizes the largest
exponent-dividing-three quotient and proves it finite by Nagy's theorem. -/
theorem finite_max_of_fg (h : IsMoufang m e) (fg : FinitelyGenerated m e) :
    FiniteMaxQuotient m := by
  let r (x y : T) : Prop :=
    ∀ (U : Type) (n : U → U → U) (i : U), IsMoufang n i →
      ∀ f : T → U, Function.Surjective f → (∀ a b, f (m a b) = n (f a) (f b)) →
        (∀ a, third n a = i) → f x = f y
  let R : Setoid T := {
    r := r
    iseqv := {
      refl := fun _ _ _ _ _ _ _ _ _ => rfl
      symm := fun u U n i l f s d c => (u U n i l f s d c).symm
      trans := fun u v U n i l f s d c => (u U n i l f s d c).trans (v U n i l f s d c) } }
  let q := Quotient.mk R
  have sur : Function.Surjective q := Quotient.mk_surjective
  have compat (x y a b : T) (u : q x = q a) (v : q y = q b) : q (m x y) = q (m a b) := by
    have ux : r x a := Quotient.exact u
    have vy : r y b := Quotient.exact v
    apply Quotient.sound
    intro U n i l f s d c
    rw [d,d,ux U n i l f s d c,vy U n i l f s d c]
  obtain ⟨p,L,prod⟩ := h.quotient_loop q sur compat
  have cube (u : Quotient R) : third p u = q e := by
    obtain ⟨x,rfl⟩ := sur u
    rw [third,← prod,← prod]
    apply Quotient.sound
    intro U n i l f s d c
    have unit : f e = i := by
      apply (l.bijL (f e)).1
      rw [← d,h.unitL,l.unitR]
    rw [d,d,unit]
    exact c _
  refine ⟨Quotient R,p,q e,q,L,nagy_finite L (fg_image h L fg q sur prod) cube,
    sur,prod,cube,?_⟩
  intro U n i l f s d c
  exact ⟨Quotient.lift f (fun _ _ (u : r _ _) => u U n i l f s d c),rfl⟩

theorem exp3_fg (h : IsMoufang m e) (fg : FinitelyGenerated m e) : Exp3Input m :=
  fun _ _ _ l f s d cube => nagy_mlt l (fg_image h l fg f s d) cube

theorem exp3_max (mx : FiniteMaxQuotient m) : Exp3Input m := by
  obtain ⟨V,p,o,q,_,fin,_,_,_,fac⟩ := mx
  intro U n i l f s d c
  obtain ⟨g,rfl⟩ := fac _ _ _ l f s d c
  have : Finite U := Finite.of_surjective g s.of_comp
  exact nagy_mlt l (finite_fg _ _) c

/-- Theorem B under its original finite largest quotient hypothesis. -/
theorem theorem_B_max (h : IsMoufang m e) (mx : FiniteMaxQuotient m) : Positive h :=
  positive h (exp3_max mx)

/-- The finitely generated case of Theorem B. -/
theorem theorem_B_fg (h : IsMoufang m e) (fg : FinitelyGenerated m e) :
    Positive h := positive h (exp3_fg h fg)

theorem theorem_B_finite [Finite T] (h : IsMoufang m e) : Positive h :=
  theorem_B_fg h (finite_fg _ _)

theorem doro_fg (h : IsMoufang m e) (fg : FinitelyGenerated m e)
    (hn : Nucleus m = {e}) : Normal m e (Commutant m) :=
  (theorem_B_fg h fg).2.2 hn

#print axioms finite_max_of_fg
#print axioms order_three
#print axioms theorem_B_max
#print axioms theorem_B_fg
#print axioms theorem_B_finite
#print axioms doro_fg
end Doro
end
