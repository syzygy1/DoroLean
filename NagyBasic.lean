module

public import DoroCubes

/-! Elementary associator identities in commutative Moufang loops of exponent three. -/
@[expose] public noncomputable section
namespace Doro.CML
open IsMoufang
set_option autoImplicit false
set_option maxHeartbeats 1000000

class Laws (T : Type) extends Mul T, One T, Inv T where
  loop : IsMoufang (· * ·) (1:T)
  comm : ∀ x y : T, x*y = y*x
  sq : ∀ x : T, x*x = x⁻¹
  cancel : ∀ x : T, x⁻¹*x = 1

variable {T : Type} [Laws T]
theorem loop : IsMoufang (· * ·) (1:T) := Laws.loop
theorem cm (x y : T) : x*y = y*x := Laws.comm _ _
theorem inj (x : T) : Function.Injective (fun y => x * y) := (loop.bijL x).1
@[simp] theorem le (x : T) : 1*x=x := loop.unitL _
@[simp] theorem re (x : T) : x*1=x := loop.unitR _
@[simp] theorem sq (x : T) : x*x=x⁻¹ := Laws.sq _
@[simp] theorem il (x : T) : x⁻¹*x=1 := Laws.cancel _
@[simp] theorem ir (x : T) : x*x⁻¹=1 := by rw [cm,il]
@[simp] theorem iv (x : T) : x⁻¹⁻¹=x := inj x⁻¹ ((ir _).trans (il _).symm)
@[simp] theorem io : (1:T)⁻¹=1 := (sq _).symm.trans (le _)
@[simp] theorem cl (x y : T) : x⁻¹*(x*y) = y := loop.invL _ _ _ (il x)
@[simp] theorem cr (x y : T) : x*(x⁻¹*y) = y := loop.invL _ _ _ (ir x)
@[simp] theorem dbl (x y : T) : x*(x*y)=x⁻¹*y := by rw [← sq]; exact (loop.altL x y).symm
theorem mf (x y z : T) : (x*y)*(x*z)=x⁻¹*(y*z) := by
  rw [cm x z]
  exact (loop.mf x y z).trans ((cm _ x).trans (dbl _ _))
@[simp] theorem im (x y : T) : (x*y)⁻¹=x⁻¹*y⁻¹ := by rw [← sq,mf,sq]
theorem bol (x y z : T) : x*(y*(x*z))=(x⁻¹*y)*z := by
  rw [← sq,← show (x*y)*x = (x*x)*y by rw [cm _ x,dbl,sq]]
  exact (loop.bol x y z).symm
theorem selfinv {x : T} (h : x=x⁻¹) : x=1 := by
  have d : x*x=1 := by rw [← ir x]; exact congrArg (x * ·) h
  exact h.trans ((sq _).symm.trans d)

def D (x y z : T) := (x*y)⁻¹*(y*(x*z))
def a (x y z : T) := ((x*y)*z)*(x*(y*z))⁻¹

theorem DE (x y z : T) : y * D x y z = (x⁻¹*y)*(x*z) := by
  unfold D
  rw [bol,im,cm x⁻¹ y⁻¹,dbl,iv,cm y x⁻¹]

theorem Dcan (x y z : T) : D y x (D x y z) = z := by
  change (y*x)⁻¹*(x*(y*D x y z))=z
  rw [DE,bol,dbl,iv,cm y x,cl]

theorem Ds (x y z : T) : D x (x⁻¹*y) z = D x y z := by
  unfold D at *
  rw [cr,← show y*((x*y)⁻¹*(y*(x*z))) = (x⁻¹*y)*(x*z) from DE x y z,cl]

theorem Ds' (x y z : T) : D x (x*y) z = D x y z := by
  simpa only [cl] using (Ds x (x*y) z).symm

theorem Df (x y z : T) : D (y*x) y z = D x y z := by
  rw [← Dcan y (y*x) (D x y z),Ds',Dcan]

theorem Df' (x y z : T) : D (y⁻¹*x) y z = D x y z := by
  simpa only [cr] using (Df (y⁻¹*x) y z).symm

theorem Drot (x y z : T) : D y x⁻¹ z = D x y z := by
  rw [← Df x y z,← Ds (y*x) y,im,cm _ y,cr,cm y x]
  simpa only [iv] using (Df' y x⁻¹ z).symm

theorem Dii (x y z : T) : D x⁻¹ y⁻¹ z = D x y z := by rw [Drot,Drot]

theorem Dmul (x y u v : T) : D x y (u*v)=D x y u * D x y v := by
  rw [← Dii x y (u*v)]
  unfold D
  rw [mf,mf,mf,im,iv,iv,iv]

theorem Ddiv (x y z : T) : D z y x = x * (a x y z)⁻¹ := by
  rw [← Dii z y x]
  unfold a D
  rw [im,iv,im ((x*y)*z) _,iv (x*(y*z)),bol,cm (x*y) z,im z,im x,bol,iv x,cm x z⁻¹,cm _ (y*z),iv y,cm z y,cm y⁻¹]

theorem arev (x y z : T) : a z y x = (a x y z)⁻¹ := by
  unfold a
  rw [im ((x*y)*z) _,iv,cm z y,cm y x,cm z (x*y),cm (y*z) x,cm]

theorem ai₁ (x y z : T) : a x⁻¹ y z = (a x y z)⁻¹ := by
  have d : D z y x⁻¹ = (D z y x)⁻¹ := by rw [← sq,Dmul,sq]
  rw [Ddiv,Ddiv,im] at d
  simpa only [iv] using congrArg (fun r : T => r⁻¹) (inj _ d)

theorem ai₃ (x y z : T) : a x y z⁻¹ = (a x y z)⁻¹ := by
  rw [arev,ai₁,arev,iv]

theorem as₂ (x y z : T) : a x (z*y) z = a x y z := by
  have d := Ds' z y x
  rw [Ddiv,Ddiv] at d
  simpa only [iv] using congrArg (fun r : T => r⁻¹) (inj _ d)

theorem as₃ (x y z : T) : a x y (y⁻¹*z) = a x y z := by
  have d := Df' z y x
  rw [Ddiv,Ddiv] at d
  simpa only [iv] using congrArg (fun r : T => r⁻¹) (inj _ d)

theorem sw₂ (x y z : T) : a x z y = (a x y z)⁻¹ := by
  have d := as₃ x (z*y) z
  rw [im,cm _ z,cr,as₂] at d
  have t := as₂ x (y*z) y⁻¹
  rw [cl,cm y z,d,ai₃] at t
  rw [← t,iv]

theorem cyc (x y z : T) : a x y z = a y z x := by rw [← iv (a x y z),← sw₂,arev,iv]
theorem sw₁ (x y z : T) : a y x z = (a x y z)⁻¹ := by rw [cyc y,sw₂]
theorem ai₂ (x y z : T) : a x y⁻¹ z = (a x y z)⁻¹ := by rw [cyc,ai₁,← cyc]
theorem move (x y z : T) : D x y z = z*a x y z := by rw [Ddiv,arev,iv]
theorem zero (x y z : T) : a x y z = 1 ↔ D x y z = z := by
  rw [move]; exact ⟨fun h => by rw [h,re],fun h => inj z (h.trans (re z).symm)⟩
theorem assoc (x y z : T) : a x y z = 1 ↔ x*y*z=x*(y*z) := by
  unfold a
  constructor
  · intro h
    exact inj ((x*(y*z))⁻¹) ((cm _ _).trans (h.trans (il _).symm))
  · intro h
    rw [h,ir]

@[simp] theorem axx (x y : T) : a x x y = 1 := selfinv (sw₁ x x y)
@[simp] theorem axz (x y : T) : a x y x = 1 := selfinv (arev x y x)
@[simp] theorem ayy (x y : T) : a x y y = 1 := selfinv (sw₂ x y y)
@[simp] theorem ao (x y : T) : a 1 x y = 1 := (assoc ..).mpr (by rw [le,le])
@[simp] theorem ao' (x y : T) : a x 1 y = 1 := by rw [cyc,ao]
@[simp] theorem ao'' (x y : T) : a x y 1 = 1 := by rw [cyc,cyc,ao]

theorem Dinv (x y z : T) : D x y z⁻¹ = (D x y z)⁻¹ := by rw [← sq,Dmul,sq]
theorem Da (x y b c d : T) : D x y (a b c d)=a (D x y b) (D x y c) (D x y d) := by
  simp only [a,Dmul,Dinv]

theorem fix (x y z : T) : a (a x y z) x y = 1 := by
  have d := Dcan y x z
  rw [move y x,sw₁,Dmul,Dinv,move x y z] at d
  have t : (D x y (a x y z))⁻¹ = (a x y z)⁻¹ := inj (z*a x y z) (d.trans (by dsimp; rw [cm _ (a x y z)⁻¹,cm z,cl]))
  rw [cyc,zero]
  simpa only [iv] using congrArg (fun r : T => r⁻¹) t
end Doro.CML
end
