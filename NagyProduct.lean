module

public import NagyBasic

/-! Expansion of the associator of a product and fixed-point identities. -/
@[expose] public noncomputable section
namespace Doro.CML
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {T : Type} [Laws T]

theorem Dsq (x y z : T) : D x y (D x y z) = D y x z := by
  rw [move x y z,Dmul, (zero ..).mp (by rw [← cyc,fix] : a x y (a x y z) = 1),
    move,move y x,sw₁ x y,cm z,cm (a x y z * z) (a x y z),dbl,cm]

theorem Dneg (x y z : T) : D x y⁻¹ z = D y x z := by rw [move,move,ai₂,sw₁ x y]
theorem Dneg' (x y z : T) : D x⁻¹ y z = D y x z := by rw [move,move,ai₁,sw₁ x y]

theorem shuffle (x y p q c : T) (h : (x*y)*c=(x*p)*(y*q)) :
    (x⁻¹*y)*c=D x y p * ((x⁻¹*y)*D y x q) := by
  have H (u v : T) : x*(u*v)=(x⁻¹*u)*(x⁻¹*v) := by rw [mf,iv]
  have e := congrArg (fun r => x*r) h
  rw [H,cl,H _ (y*q),cl] at e
  have d (r s t : T) : (s*t)*D s t r = t*(s*r) := cr _ _
  rw [← d c x⁻¹ y,← d q y x⁻¹,cm y x⁻¹,Dneg',Dneg] at e
  have E := congrArg (D x y) e
  rw [Dmul,Dcan,Dmul _ _ p,Dmul x y (x⁻¹*y),Dsq,
      show D x y (x⁻¹*y) = x⁻¹*y by rw [Dmul,Dinv,move,move,axz,ayy,re,re]] at E
  exact E

theorem prod_aux (x y p q c : T) (h : (x*y)*c=(x*p)*(y*q)) :
    c = (D x y p * D y x q) * (a (D x y p) (D y x q) (x⁻¹*y))⁻¹ := by
  have hs := shuffle x y p q c h
  rw [cm (x⁻¹*y) (D y x q)] at hs
  have u (v b t : T) : (v*b) * (a v b t)⁻¹ = t⁻¹*(v*(b*t)) := by
    have e : (v*b)*(t*(a v b t)⁻¹) = v*(b*t) := by
      rw [← sw₁ v b,← move,D,cm b v,cr]
    have f : a t (a v b t) (v*b) = 1 := by
      apply (zero ..).mpr
      have l := fix t v b
      rw [cyc t v b] at l
      have r := fix b t v
      rw [← cyc v b t] at r
      rw [Dmul,move,move,cyc t _ v,cyc t _ b,sw₂ (a v b t) t v,l,r,io,re,re]
    have g : a (v*b) t (a v b t)⁻¹ = 1 := by rw [cyc,ai₂,f,io]
    have j : a t (v*b) (a v b t)⁻¹ = 1 := by rw [sw₁, g,io]
    rw [← e,← (assoc ..).mp g,cm (v*b) t,(assoc ..).mp j,cl]
  rw [u,← hs,cl]

theorem product (b c x y : T) :
    a b c (x*y) = D x y (a b c x) * D y x (a b c y) ∧
    a (D x y (a b c x)) (D y x (a b c y)) (x⁻¹*y) = 1 := by
  have d (f g : T) := prod_aux x y (a f g x) (a f g y) (a f g (x*y))
    (by simpa only [move] using Dmul f g x y)
  have e := d c b
  rw [sw₁ b c,sw₁ b c,sw₁ b c,Dinv,Dinv,ai₁,ai₂,iv,← im] at e
  have t := congrArg (fun z : T => z⁻¹) e
  rw [iv,im,iv,iv] at t
  have h := d b c
  have u := selfinv (inj _ (t.symm.trans h))
  rw [u,io,re] at h
  exact ⟨h,u⟩

theorem prodA (b c x y : T) : a b c (x*y) =
    (a b c x * a (a b c x) x y) * (a b c y * a (a b c y) y x) := by
  rw [(product b c x y).1,move,move,← cyc (a b c x),← cyc (a b c y)]

theorem killMul {b c x y : T} (hx : a b c x = 1) (hy : a b c y = 1) :
    a b c (x*y) = 1 := by rw [prodA,hx,hy,ao,ao,le,le]

theorem killLeft {b c x y : T} (hx : a b c x = 1) (h : a b c (x*y)=1) : a b c y=1 := by
  rw [← cl x y]
  exact killMul (by rw [ai₃,hx,io]) h

theorem pair (b c x y : T) : a (a b c x) (a b c y) y = 1 := by
  have t := (product b c x (x*y)).2
  rw [cl,Ds',Df] at t
  have h := congrArg (D y x) t
  rw [Da,Dcan,Dsq,(product b c x y).1,Dmul,Dsq,Dcan,
    show D y x y = y by rw [move,axz,re],show D y x 1 = 1 by rw [move,ao'',le]] at h
  have k : a (a b c x) y (D y x (a b c x))=1 := by
    rw [move]
    apply killMul (axz _ _)
    rw [← cyc (a b c x) y x,cyc,cyc,fix]
  rw [sw₂] at h
  have h' := congrArg (fun r : T => r⁻¹) h
  rw [iv,io] at h'
  rw [sw₂,killLeft k h',io]

theorem pair' (b c x y : T) : a (a b c x) (a b c y) c = 1 := by
  apply killLeft (pair b c x y)
  have t := pair b c x (y*c)
  have e : a b c (y*c)=a b c y := by rw [cm y c,← as₃ b c (c*y),cl]
  rwa [e] at t

theorem fixed₁ {b c u v : T} (h : a b c u = 1) (k : a b c v = 1) (w : T) :
    D b c (a u v w) = a u v (D b c w) := by
  rw [Da,(zero ..).mp h,(zero ..).mp k]

theorem fixed₂ {b c u v w : T} (h : a b c u = 1) (k : a b c v = 1) (l : a b c w = 1) :
    a b c (a u v w) = 1 := by rw [zero,fixed₁ h k,(zero ..).mp l]

theorem zs {x y z : T} (h : a x y z=1) : a y x z=1 := by rw [sw₁,h,io]
theorem zt {x y z : T} (h : a x y z=1) : a x z y=1 := by rw [sw₂,h,io]
theorem zr {x y z : T} (h : a x y z=1) : a y z x=1 := by rw [← cyc,h]
theorem zrr {x y z : T} (h : a x y z=1) : a z x y=1 := zr (zr h)
theorem zi {x y z : T} (h : a x y z=1) : a x⁻¹ y z=1 := by rw [ai₁,h,io]
theorem zii {x y z : T} (h : a x y z=1) : a x y⁻¹ z=1 := by rw [ai₂,h,io]

theorem lin {x y : T} (b c : T) (h : a x y (a b c x) = 1) (k : a x y (a b c y) = 1) :
    a b c (x*y) = a b c x * a b c y := by
  rw [(product ..).1,(zero ..).mp h,(zero ..).mp (zs k)]

theorem lin' {x y b c : T} (h : a x y b=1) (k : a x y c=1) :
    a b c (x*y) = a b c x * a b c y :=
  lin b c (fixed₂ h k (axz ..)) (fixed₂ h k (ayy ..))

theorem lin₁ {x y b c : T} (h : a x y b=1) (k : a x y c=1) :
    a (x*y) b c = a x b c * a y b c := by rw [cyc,lin' h k,cyc x,cyc y b c]

theorem pair_left (b c x y : T) : a (a b c x) (a b c y) b = 1 := by
  have t := pair' c b x y
  rw [sw₁ b c,sw₁ b c,ai₁,ai₂,iv] at t
  exact t

theorem pairx (b c x y : T) : a (a b c x) (a b c y) x = 1 := zs (pair b c y x)

theorem product_lin (b c x y : T) : a b c (x*y) =
    (a b c x * a b c y) * (a (a b c x) x y * a (a b c y) y x) := by
  let p := a b c x
  let q := a b c y
  let r := a p x y
  let s := a q y x
  have t : a p q r = 1 := fixed₂ (axz ..) (pairx ..) (pair ..)
  have f : a p q s = 1 := fixed₂ (ayy ..) (pair ..) (pairx ..)
  have k : a r s q = 1 := by
    change a (a p x y) (a q y x) q = 1
    rw [cyc p,cyc q,sw₁ x y,ai₂,pair,io]
  rw [prodA]
  change p*r*(q*s) = p*q*(r*s)
  rw [(assoc ..).mp (killMul (zt t) (by
    have d := pairx x y p q
    change a p r s = 1
    change a p (a p x y) (a q y x) = 1
    rw [cyc p x y,cyc q y x,sw₁ x y,ai₃,cyc p,d,io])),
    ← (assoc ..).mp (zt k),cm r q,(assoc ..).mp (zrr k),
    ← (assoc ..).mp (killMul t f)]
end Doro.CML
end
