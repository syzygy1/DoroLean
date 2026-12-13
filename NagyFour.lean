module

public import NagyProduct

/-! Symmetry of the repeated associator and its consequences. -/
@[expose] public noncomputable section
namespace Doro.CML
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {T : Type} [Laws T]

/-- Fixed-point version of Bruck's four-variable identities. -/
theorem fourB (w x y z : T) : a (a (a w x y) w z) w x = 1 := by
  let r := a w x y
  let b := a w x z
  have E : a r b w=1 := pair_left .. 
  have F : a z b (a r w z)=1 := by
    change a z (a w x z) (a r w z)=1
    rw [sw₂ w z x,cyc r w z,ai₂,cyc z,pair',io]
  rw [cyc (a (a w x y) w z),zero]
  change D w x (a r w z)=a r w z
  rw [fixed₁ (zr (fix ..)) (axz ..),move]
  change a r w (z*b) = _
  rw [(product ..).1,(zero ..).mp F,zt E,move,ao'',re,re]

theorem fourStep (w x y z : T) :
    let r := a w x y
    let p := a r w z
    let q := a r x z
    a p x z = D q r (a q w z) := by
  let r := a w x y
  let b := a w x z
  let p := a r w z
  let q := a r x z
  have E : a r b z=1 := pair ..
  have F : a q b z=1 := by
    change a (a r x z) (a w x z) z = 1
    rw [cyc r,cyc w,pair']
  have L : a w b p = 1 := by
    change a w (a w x z) (a r w z) = 1
    rw [sw₂ w z x,cyc r w z,ai₂,cyc w,pair_left,io]
  have M : a w b (a q w z) = 1 := by
    change a w (a w x z) (a q w z) = 1
    rw [sw₂ w z x,cyc q w z,ai₂,cyc w,pair_left,io]
  have P : a r q p = 1 := by
    change a r (a r x z) (a r w z)=1
    rw [sw₂ r z x,sw₂ r z w,ai₂,ai₃,iv,cyc r,pair_left]
  have ev (u : T) (h : a u b z=1) (k : a w b (a u w z)=1) : a u (w*b) z = a u w z := by
    rw [← cyc z, (product ..).1, (zero ..).mp (by rwa [cyc z u w] : a w b (a z u w)=1),
      zr (zr h),move,ao'',re,re,cyc z]
  have H := Da x z r w z
  have j : D x z r = r*q := by rw [move,← cyc r]
  have k : D x z w = w*b := by rw [move,← cyc w]
  rw [j,k,move x z z,ayy,re,cyc (r*q), (product ..).1,← cyc r,← cyc q,ev r E L,ev q F M,
    (zero ..).mp P,move x z (a r w z),← cyc (a r w z)] at H
  exact inj p H

theorem fourEq (w x y z : T) : a (a (a w x y) w z) x z = a (a (a w x y) x z) w z := by
  have h := fourStep w x⁻¹ y z
  dsimp only at h
  rw [ai₂ w x,ai₁ (a w x y), ai₂ (a (a w x y) w z)⁻¹,ai₁,iv,ai₁ (a w x y),ai₂,iv,Dneg] at h
  have d := fourStep w x y z
  dsimp only at d
  rw [d,move,move,sw₁ (a (a w x y) x z)] at h
  have e := selfinv (inj _ h)
  rw [d,move,e,re]

theorem fourC (w x y z : T) : a (a (a w x y) w z) x z = 1 := by
  let r := a w x y
  let p := a r w z
  let q := a r x z
  have f : a p w x=1 := fourB ..
  have g : a q x w=1 := by
    have t := fourB x w y z
    rw [sw₁ w x,ai₁,ai₁] at t
    simpa only [iv,io] using congrArg (fun t : T => t⁻¹) t
  have u : a r (w*x) z = p*q := by
    rw [← cyc z,(product ..).1,cyc z r w,cyc z r x,(zero ..).mp (zr f),(zero ..).mp (zr g)]
  have l : a p q w=1 := by
    change a (a r w z) (a r x z) w = 1
    rw [sw₂ r z w,sw₂ r z x,ai₁,ai₂,iv,pairx]
  have n : a p q x=1 := by
    change a (a r w z) (a r x z) x = 1
    rw [sw₂ r z w,sw₂ r z x,ai₁,ai₂,iv,pair]
  have o : a p q z=1 := by
    change a (a r w z) (a r x z) z = 1
    rw [sw₂ r z w,sw₂ r z x,ai₁,ai₂,iv,pair']
  have v : a p w z=1 := by
    change a (a r w z) w z=1
    rw [cyc r w z,fix]
  have v' : a q x z=1 := by
    change a (a r x z) x z=1
    rw [cyc r x z,fix]
  have e : a p x z = a q w z := fourEq w x y z
  have t := fix (w*x) z r
  rw [← cyc r,u,lin₁ (killMul l n) o,← cyc z p,← cyc z q,
    (product z p w x).1,(product z q w x).1,cyc z p w,cyc z p x,cyc z q x,cyc z q w,v,v',← e,
    move w x 1,ao'',re,move x w 1,ao'',re,le,re,move,move,sw₁ w x,cm _ (a p x z * _),
    mf,ir,re] at t
  exact (by simpa only [iv,io] using congrArg (fun r : T => r⁻¹) t : a p x z = 1)

theorem fix' (u v x : T) : a (a u v x) v x=1 := by rw [cyc u v x,fix]
theorem fix'' (u v x : T) : a (a u v x) u x=1 := by rw [sw₁ v u,ai₁,fix',io]

theorem fSk (w x y z : T) : a (a w x y) w z = (a (a w x z) w y)⁻¹ := by
  have K (s t : T) : a w (s*t) (a (a w x s) s t) = 1 := by
    rw [cyc w x s,cyc x s w,← cyc (a (a s w x) s t)]
    exact killMul (zt (fourB ..)) (fourC ..)
  have p := zr (fix'' w x (y*z))
  rw [product_lin,cm (a w x y * a w x z)] at p
  have t := killLeft (killMul (K y z) (by rw [cm y z]; exact K z y)) p
  have eval (s t : T) : a w (s*t) (a w x s) = a (a w x s) w t := by
    have k : a (a (a w x s) w t) s t = 1 := by rw [sw₂ w s x,ai₁,ai₁,fourC,io]
    rw [← cyc (a w x s), (product ..).1,fix'',move s t 1,ao'',re,le,(zero ..).mp (zs (zr k))]
  rw [lin' (pair_left w x y z) (killMul (pairx ..) (pair ..)),eval,cm y z,eval] at t
  exact inj (a (a w x z) w y) (by dsimp; rw [cm, t,ir])

theorem fcy (w x y z : T) : a (a w x y) w z = a (a w y z) w x := by
  rw [sw₂ w y x,ai₁,fSk w y,iv]

theorem frot (w x y z : T) : a (a x y w) w z = a (a y z w) w x := by
  rw [← cyc w x y,← cyc w y z,fcy]

theorem fzero (w x y z : T) (h : a w x z = 1) : a (a w x y) w z=1 := by
  rw [fSk,h,ao,io]

theorem pairW (w b c d t : T) : a w (a w b c) (a w d t) = 1 := by
  let k := fun x y z r => a w (a w x y) (a w z r)
  have sw (x y z r : T) : k x y z r = k y r z x := by
    unfold k
    rw [← cyc (a w z r),fcy w z,← cyc (a w x y),fcy w x,
        ← cyc (a w z x),fcy w z,← cyc (a w y r)]
  have sk (x y z r : T) : k x y z r = (k x y r z)⁻¹ := by
    unfold k
    rw [sw₂ w z r,ai₃,iv]
  have e : k b c d t = k d t b c := by
    rw [sw,sk,sw,sk,iv]
    unfold k
    rw [sw₂ w d t,sw₂ w b c,ai₂,ai₃,iv]
  exact selfinv (e.trans (sw₂ ..))

theorem newaxis (b c x y z : T) : a (a (a b c x) x y) x z=1 := by
  rw [cyc (a b c x) x y, fcy x y (a b c x) z,fcy x (a b c x) z y]
  rw [← cyc x b c,cyc (a x z y),pairW]
end Doro.CML
end
