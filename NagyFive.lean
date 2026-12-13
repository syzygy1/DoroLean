module

public import NagyFour

/-! Interchange of the two repeated arguments of a five-variable associator. -/
@[expose] public noncomputable section
namespace Doro.CML
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {T : Type} [Laws T]

/-- If x and y associate with w, the associator operator based at w is
multiplicative on their product. -/
theorem oneLin {w x y : T} (z : T) (h : a w x y = 1) :
    a (x*y) w z = a x w z * a y w z := by
  rw [cyc (x*y),cyc x,cyc y w]
  apply lin
  · rw [← cyc x w z, ← cyc (a x w z)]
    exact fzero _ _ _ _ (zs h)
  · rw [← cyc y w z, ← cyc (a y w z),sw₂, fzero y w z x (zs (zt h)),io]

theorem oneLin' {w x y : T} (z : T) (h : a w x y = 1) :
    a (x*y) z w = a x z w * a y z w := by
  rw [sw₂ (x*y) w z,oneLin z h,im,sw₂ x w z,sw₂ y w z]

theorem pairWmul (w b c d t p q r s : T) :
    a w (a w b c * a w d t) (a w p q * a w r s) = 1 :=
  killMul (zt (killMul (pairW ..) (pairW ..))) (zt (killMul (pairW ..) (pairW ..)))

def f (x y u b z : T) := a (a (a x y u) u b) b z

theorem fsum (x y u b z : T) :
    f x y u b z * f x y u z b = f z x b u y * f b x z u y := by
  have E := product_lin (a x y u) u b z
  have t (r : T) : a (a x y u) u r = a (a x u r) u y := by
    rw [frot u x y,frot u y r,cyc r x u]
  rw [t (b*z),product_lin x u] at E
  have d (r s : T) : a (a x u r) r s = a (a s x r) r u := by rw [frot r x u,frot r u s]
  rw [d b z,d z b,cyc x u b,cyc x u z,← cyc u (a z x b) b,← cyc u (a b x z) z,oneLin y (pairWmul ..),oneLin y (pairW ..),oneLin y (pairW ..) ] at E
  rw [← cyc x u b,← cyc x u z,← t,← t,cyc u (a z x b),cyc u (a b x z)] at E
  exact inj _ E.symm

theorem separate {b c r s : T} (h : b*c=r*s) (g : b⁻¹*c=r⁻¹*s) : b=r := by
  have t := congrArg₂ (· * ·) h g
  rw [cm b,cm b⁻¹,mf,ir,re,cm r,cm r⁻¹,mf,ir,re] at t
  have d : c=s := by simpa only [iv] using congrArg (fun z : T => z⁻¹) t
  rw [d,cm b s,cm r s] at h
  exact inj s h

theorem fswitch (x y u b z : T) : f x y u b z = f z x b u y := by
  apply separate (fsum x y u b z)
  have e := fsum x y u b z⁻¹
  unfold f at *
  simp only [ai₁,ai₂,ai₃,iv] at e
  exact e

theorem fsym (x y u b z : T) : f x y u b z = f x y b u z := by
  rw [fswitch,fswitch,fswitch]
end Doro.CML
end
