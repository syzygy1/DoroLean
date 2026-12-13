module

public import Doro
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.Group

/-!
# Translations by cubes in arbitrary Moufang loops
This file proves Lemma 1 of the note, directly from the loop axioms in Doro.lean.
The subgroup K is generated in the full permutation group by all conjugates
of translations by cubes under the multiplication group G.
-/
@[expose] public noncomputable section
namespace Doro.IsMoufang
open Equiv
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {T : Type} {m : T → T → T} {e : T}

def op (m : T → T → T) (x y : T) := m y x

lemma flex (h : IsMoufang m e) (x y : T) : m x (m y x) = m (m x y) x := by
  simpa only [h.unitL, h.unitR] using h.mf x e y

theorem opposite (h : IsMoufang m e) : IsMoufang (op m) e where
  unitL := h.unitR
  unitR := h.unitL
  bijL := h.bijR
  bijR := h.bijL
  mf x y z := (h.mf x z y).trans (h.flex x (m z y)).symm

lemma altL (h : IsMoufang m e) (x y : T) : m (m x x) y = m x (m x y) := by
  obtain ⟨z,rfl⟩ := (h.bijR x).2 y
  rw [h.mf, h.flex x z, h.flex]

lemma altR (h : IsMoufang m e) (x y : T) : m y (m x x) = m (m y x) x :=
  h.opposite.altL x y

def L (h : IsMoufang m e) (x : T) : Perm T := Equiv.ofBijective _ (h.bijL x)
def R (h : IsMoufang m e) (x : T) : Perm T := Equiv.ofBijective _ (h.bijR x)
def M (h : IsMoufang m e) (x : T) : Perm T := h.R x * h.L x
lemma lapp (h : IsMoufang m e) (x y : T) : h.L x y = m x y := rfl
lemma rapp (h : IsMoufang m e) (x y : T) : h.R x y = m y x := rfl
lemma mapp (h : IsMoufang m e) (x y : T) : h.M x y = m (m x y) x := rfl

lemma invL (h : IsMoufang m e) (x y z : T) (hy : m x y = e) :
    m x (m y z) = z := by
  apply (h.bijR x).1
  change m (m x (m y z)) x = m z x
  rw [← h.mf,hy,h.unitL]

lemma invR (h : IsMoufang m e) (x y z : T) (hy : m y x = e) :
    m (m z y) x = z := h.opposite.invL x y z hy

/-- Left Bol identity derived from the middle Moufang identity. -/
lemma bol (h : IsMoufang m e) (x u v : T) :
    m (m (m x u) x) v = m x (m u (m x v)) := by
  obtain ⟨b,hb⟩ := (h.bijL (m x v)).2 e
  change m (m x v) b = e at hb
  obtain ⟨t,ht⟩ := (h.bijL (m b x)).2 e
  change m (m b x) t = e at ht
  have ha (w : T) : m (m (m x w) x) t = m x (m w (m x v)) := by
    have d := h.mf x (m w (m x v)) b
    rw [h.invR _ _ w hb] at d
    rw [← d,h.invR _ _ _ ht]
  have d := ha e
  rw [h.unitR,h.unitL,← h.altL] at d
  have et : t = v := (h.bijL (m x x)).1 d
  exact et ▸ ha u

def AutoT (m : T → T → T) (A B H : Perm T) : Prop :=
  ∀ x y, m (A x) (B y) = H (m x y)

lemma leftLift (h : IsMoufang m e) (x : T) :
    AutoT m (h.M x) (h.L x)⁻¹ (h.L x) := by
  intro u v
  rw [mapp,h.bol,← h.lapp x ((h.L x)⁻¹ v),Perm.inv_def, Equiv.apply_symm_apply]
  rfl

lemma rightLift (h : IsMoufang m e) (x : T) :
    AutoT m (h.R x)⁻¹ (h.M x) (h.R x) := by
  intro u v
  rw [mapp,← h.flex]
  exact h.opposite.leftLift x v u

variable {A B H A' B' H' : Perm T}

lemma AutoT.comp (a : AutoT m A B H) (b : AutoT m A' B' H') :
    AutoT m (A*A') (B*B') (H*H') := by
  intro x y
  simp only [Perm.mul_apply, a _ _, b _ _]

lemma AutoT.inv (a : AutoT m A B H) : AutoT m A⁻¹ B⁻¹ H⁻¹ := by
  intro x y
  apply H.injective
  rw [← a]
  simp only [Perm.inv_def, Equiv.apply_symm_apply]

lemma same (h : IsMoufang m e) (a : AutoT m A B H) (he : H e = e)
    (be : B e = e) : A = H ∧ B = H := by
  have d : A = H := Perm.ext (fun x => by simpa only [be,h.unitR] using a x e)
  exact ⟨d, Perm.ext (fun y => by simpa only [d,he,h.unitL] using a e y)⟩

def G (h : IsMoufang m e) : Subgroup (Perm T) :=
  Subgroup.closure (Set.range h.L ∪ Set.range h.R)

lemma liftG (h : IsMoufang m e) {g : Perm T} (hg : g ∈ h.G) :
    ∃ A B, AutoT m A B g := by
  induction hg using Subgroup.closure_induction with
  | mem f hf =>
    rcases hf with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨_,_,h.leftLift x⟩
    · exact ⟨_,_,h.rightLift x⟩
  | one => exact ⟨1,1,fun _ _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨_,_,a⟩ := hx
    obtain ⟨_,_,b⟩ := hy
    exact ⟨_,_,a.comp b⟩
  | inv x _ hx =>
    obtain ⟨_,_,a⟩ := hx
    exact ⟨_,_,a.inv⟩

lemma conjL (h : IsMoufang m e) (p : AutoT m A B H) (ha : A e = e) (x : T) :
    H * h.L x * H⁻¹ = h.L (A x) := by
  have d : B = H := Perm.ext fun y => by simpa only [ha,h.unitL] using p e y
  apply mul_inv_eq_iff_eq_mul.mpr
  exact Perm.ext fun y => by simpa only [d,Perm.mul_apply,lapp] using (p x y).symm

lemma conjR (h : IsMoufang m e) (p : AutoT m A B H) (hb : B e = e) (x : T) :
    H * h.R x * H⁻¹ = h.R (B x) :=
  h.opposite.conjL (A:=B) (B:=A) (fun u v => p v u) hb x


lemma commLR (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) : h.L c = h.R c :=
  Perm.ext (fun y => hc y)

lemma opcomm {c : T} (hc : c ∈ Commutant m) : c ∈ Commutant (op m) :=
  fun y => (hc y).symm

lemma powerR (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) (x : T) :
    Commute (h.R c ^ 3) (h.R x) := by
  apply Perm.ext
  intro y
  simp only [pow_succ,pow_zero,one_mul,Perm.mul_apply,rapp]
  rw [← hc (m y x), ← h.mf c y x, ← hc y, ← hc (m c y), h.bol, hc x, hc (m (m c y) (m x c))]

def bracket {P : Type} [Group P] (r f : P) := r⁻¹ * f⁻¹ * r * f

lemma bfix {r f : Perm T} {x : T} (d : r (f x) = f (r x)) : bracket r f x = x := by
  simp only [bracket,Perm.mul_apply,d,Perm.inv_def, Equiv.symm_apply_apply]

lemma br_auto (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) (x : T) :
    let b := bracket (h.R x) (h.R c)
    AutoT m b b b ∧ b e = e ∧ b x = x ∧ b c = c := by
  have p := (((h.rightLift x).inv.comp (h.rightLift c).inv).comp
    (h.rightLift x)).comp (h.rightLift c)
  have he : bracket (h.R x) (h.R c) e = e := by
    apply bfix
    simp only [rapp,h.unitL,hc x]
  have hb : bracket (h.M x) (h.M c) e = e := by
    apply bfix
    simp only [mapp,h.unitR]
    rw [← h.mf,← h.mf,hc x]
  have s := h.same p he hb
  rw [s.1, s.2] at p
  refine ⟨p,he,bfix ?_, bfix ?_⟩
  · simp only [rapp]
    rw [← hc x, ← h.altR, hc]
  · simp only [rapp]
    rw [h.altL,hc (m c x)]

lemma br_comm (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) (x : T) :
    let b := bracket (h.R x) (h.R c)
    Commute b (h.R x) ∧ Commute b (h.R c) := by
  obtain ⟨p,_,hx,hc'⟩ := h.br_auto hc x
  exact ⟨Perm.ext (fun y => by simpa only [Perm.mul_apply, rapp, hx] using (p y x).symm),
         Perm.ext (fun y => by simpa only [Perm.mul_apply, rapp, hc'] using (p y c).symm)⟩

lemma move_cube {P : Type} [Group P] {r f : P} (d : Commute (f^3) r)
    (b : Commute (bracket r f) r ∧ Commute (bracket r f) f) : Commute f (r^3) := by
  have E1 : r⁻¹ * f * (r⁻¹)⁻¹ = f * (bracket r f)⁻¹ := by unfold bracket; group
  have E2 : f⁻¹ * r * (f⁻¹)⁻¹ = r * bracket r f := by unfold bracket; group
  have hb : (bracket r f) ^ 3 = 1 := by
    have d1 := congrArg (fun t => t^3) E1
    rw [conj_pow, b.2.symm.inv_right.mul_pow, inv_pow, inv_inv,
        mul_assoc, d.eq, inv_mul_cancel_left] at d1
    exact inv_eq_one.mp (mul_left_cancel (d1.symm.trans (mul_one _).symm))
  have d2 := congrArg (fun t => t^3) E2
  rw [conj_pow,b.1.symm.mul_pow, hb, mul_one,inv_inv,mul_assoc] at d2
  exact (inv_mul_eq_iff_eq_mul.mp d2).symm

def third (m : T → T → T) (x : T) := m (m x x) x

lemma L3 (h : IsMoufang m e) (x : T) : h.L (third m x) = h.L x ^ 3 := by
  apply Perm.ext
  intro y
  simp only [third,pow_succ,pow_zero,one_mul,Perm.mul_apply,lapp,h.bol]

lemma R3 (h : IsMoufang m e) (x : T) : h.R (third m x) = h.R x ^ 3 := by
  rw [show third m x = third (op m) x from (h.flex x x).symm]
  exact h.opposite.L3 x

lemma FcubeR (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) (x : T) :
    Commute (h.R c) (h.R (third m x)) := by
  rw [h.R3]
  exact move_cube (h.powerR hc x) (h.br_comm hc x)

lemma FcubeL (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) (x : T) :
    Commute (h.R c) (h.L (third m x)) := by
  rw [← h.commLR hc,h.L3]
  exact move_cube (h.opposite.powerR (opcomm hc) x) (h.opposite.br_comm (opcomm hc) x)

/-- Every translation by a cube is fixed under conjugation by the commutator. -/
lemma br_fixed (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) (x y : T) :
    bracket (h.R x) (h.R c) (third m y) = third m y := by
  apply bfix
  obtain ⟨x,rfl⟩ := (h.bijR c).2 x
  let b := third m y
  have d := DFunLike.congr_fun (h.FcubeL hc y).eq x
  change m (m b x) c = m b (m x c) at d
  change m (m b c) (m x c) = m (m b (m x c)) c
  rw [← hc b, h.mf, hc (m b x), d]

lemma conj_F {P : Type} [Group P] {r f : P}
    (b : Commute (bracket r f) r ∧ Commute (bracket r f) f) :
    r*f*r⁻¹ = bracket r f * f := by
  have eq : r*f = f*r*bracket r f := by unfold bracket; group
  rw [eq, ← (b.2.mul_right b.1).eq]
  group

lemma conj_cubeL (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) (x y : T) :
    Commute (h.R x * h.R c * (h.R x)⁻¹) (h.L (third m y)) := by
  rw [conj_F (h.br_comm hc x)]
  refine Commute.mul_left ?_ (h.FcubeL hc y)
  obtain ⟨p,_,_,_⟩ := h.br_auto hc x
  apply Perm.ext
  intro v
  simpa only [Perm.mul_apply, lapp, h.br_fixed hc x y] using (p (third m y) v).symm

lemma cancel_conj {P : Type} [Group P] {r f g : P}
    (d : Commute (r * f * r⁻¹) (r * g * r⁻¹)) : Commute f g := by
  have t := congrArg (fun x => r⁻¹*x*r) d.eq
  group at t
  exact t

lemma centralizes_conjL (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m)
    {g : Perm T} (hg : g ∈ h.G) (x : T) :
    Commute (h.R c) (g * h.L (third m x) * g⁻¹) := by
  obtain ⟨A,B,p⟩ := h.liftG hg
  let r := A e
  have he : ((h.R r)⁻¹ * A) e = e := by
    have d : h.R r e = A e := h.unitL _
    rw [Perm.mul_apply, ← d, Perm.inv_def, Equiv.symm_apply_apply]
  have z := h.conjL ((h.rightLift r).comp p) he x
  apply cancel_conj (r := h.R r)
  rw [h.L3, show h.R r * (g * h.L x ^ 3 * g⁻¹) * (h.R r)⁻¹ =
    (h.R r * g * h.L x * (h.R r * g)⁻¹) ^ 3 by rw [conj_pow]; group, z, ← h.L3]
  exact h.conj_cubeL hc r _

lemma opG (h : IsMoufang m e) : h.opposite.G = h.G := by
  change Subgroup.closure (Set.range h.R ∪ Set.range h.L) = _
  rw [Set.union_comm]
  rfl

lemma centralizes_conjR (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m)
    {g : Perm T} (hg : g ∈ h.G) (x : T) :
    Commute (h.R c) (g * h.R (third m x) * g⁻¹) := by
  rw [← h.commLR hc, show third m x = third (op m) x from (h.flex x x).symm]
  exact h.opposite.centralizes_conjL (opcomm hc) (by rwa [h.opG]) x

/-- K is the normal closure inside G of all left and right translations by cubes,
viewed in the permutation group on T. -/
def K (h : IsMoufang m e) : Subgroup (Perm T) :=
  Subgroup.closure {u | ∃ g ∈ h.G, ∃ x : T,
      u = g * h.L (third m x) * g⁻¹ ∨ u = g * h.R (third m x) * g⁻¹}

lemma comm_closure {P : Type} [Group P] {f : P} {S : Set P}
    (a : ∀ g ∈ S, Commute f g) : ∀ g ∈ Subgroup.closure S, Commute f g := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g h => exact a g h
  | one => exact Commute.one_right _
  | mul _ _ _ _ hx hy => exact hx.mul_right hy
  | inv _ _ hx => exact hx.inv_right

/-- Lemma 1. No finiteness hypothesis. -/
theorem lemma_one (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) :
    h.L c = h.R c ∧ h.L c ∈ h.G ∧
    (∀ g ∈ h.G, Commute (h.L c ^ 3) g) ∧ (∀ k ∈ h.K, Commute (h.L c) k) := by
  refine ⟨h.commLR hc, Subgroup.subset_closure (Or.inl ⟨c,rfl⟩), ?_, ?_⟩
  · apply comm_closure
    rintro g (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact h.opposite.powerR (opcomm hc) x
    · rw [h.commLR hc]
      exact h.powerR hc x
  · rw [h.commLR hc]
    apply comm_closure
    rintro g ⟨r,hr,x,rfl|rfl⟩
    · exact h.centralizes_conjL hc hr x
    · exact h.centralizes_conjR hc hr x

#print axioms lemma_one
end Doro.IsMoufang
end
