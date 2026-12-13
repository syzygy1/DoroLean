module

public import NagyFive

/-! Propagation of vanishing identities when adding a generator. -/
@[expose] public noncomputable section
namespace Doro.CML
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {T : Type} [Laws T]

/-- An axis w for the associator operation with parameters b,c. -/
def Safe (b c w : T) : Prop :=
  a b c w = 1 ∧ ∀ x, a (a b c x) x w = 1

def Orth (z w : T) : Prop := ∀ t, a z w t=1

theorem safe_orth {z w : T} (h : Orth z w) (c : T) : Safe z c w := by
  refine ⟨zt (h c),fun x => ?_⟩
  rw [frot x z c, frot x c w, zs (h x),ao]

theorem safe_new (b c x : T) : Safe (a b c x) x x :=
  ⟨ayy ..,fun y => zt (newaxis b c x y y)⟩

theorem partial_eval {p u w : T} (v : T) (h : a p u w=1) :
    a p (u*v) w = a p v w * a (a p v w) v u := by
  rw [← cyc w,prodA,cyc w p u,cyc w p v,h,ao,le,le]

theorem cross (p u v w : T) : a (a p v w) v u = a (a p u v) v w := by
  rw [← cyc w p v,frot v w p u]

theorem evalP {b c w : T} (h : Safe b c w) (u v : T) :
    a (a b c u) (u*v) w = a (a b c u) v w * f b c u v w := by
  rw [partial_eval v (h.2 u),cross]; rfl

theorem evalR (b c u v w : T) :
    a (a (a b c u) u v) (u*v) w = f b c u v w := by
  rw [partial_eval v (newaxis ..),cross,fix',ao,re]; rfl

theorem join {d e r : T} (h : (d*r)*(e*r)*(r*r)=1) : d*e=r⁻¹ := by
  rw [cm d r,cm e r,mf,sq,cm _ r⁻¹,dbl,iv] at h
  exact inj r (h.trans (ir _).symm)

theorem balance {b c w : T} (h : Safe b c w) (u v : T) :
    a (a b c u) v w * a (a b c v) u w = (f b c u v w)⁻¹ := by
  let p := a b c u
  let q := a b c v
  let r := a p u v
  let t := a q v u
  have pq : a (u*v) p q=1 := zrr (killMul (pairx ..) (pair ..))
  have rt : a (u*v) r t=1 := by
    change a (u*v) (a p u v) (a q v u)=1
    rw [cyc p u v,cyc q v u,sw₁ u v,ai₃,cyc (u*v),killMul (pair_left ..) (pair' ..),io]
  have both : a (u*v) (p*q) (r*t)=1 := by
    apply killLeft (ayy ..)
    change a (u*v) (p*q) ((a b c u * a b c v)*(a (a b c u) u v * a (a b c v) v u))=1
    rw [← product_lin]
    exact zt (killMul (zs (zr (pair b c u (u*v)))) (zs (zr (pair b c v (u*v)))))
  have d := h.2 (u*v)
  rw [product_lin,oneLin w both,oneLin w pq,oneLin w rt,
    evalP h u v,evalR,cm u v,evalP h v u,evalR,fsym b c v u] at d
  exact join d

theorem safe_next {b c w : T} (h : Safe b c w) (u : T) : Safe (a b c u) u w := by
  refine ⟨h.2 u,fun v => ?_⟩
  have t := balance h u v⁻¹
  unfold f at t
  rw [ai₂,ai₃ b c,ai₁,← im,ai₃ (a b c u),ai₁,ai₂,iv,balance h u v,iv] at t
  exact selfinv t

theorem gain {b c w x : T} (h : Safe b c w)
    (u : Orth (a b c x) x) (v : Orth (a b c (x*w)) (x*w)) :
    Orth (a b c x) w := by
  intro t
  have d := v t
  rw [prodA,h.1,h.2,ao,re,le,re,← cyc t] at d
  exact zr (killLeft (zrr (u t)) d)
end Doro.CML
end
