module

public import NagyDescent

/-! A coordinate version of the three parallel classes in Nagy's construction. -/
@[expose] public noncomputable section
namespace Doro.Three
open IsMoufang
set_option autoImplicit false
set_option maxHeartbeats 1500000

class Exp (T : Type) extends Mul T, One T, Inv T where
  loop : IsMoufang (· * ·) (1:T)
  sq : ∀ x : T, x*x=x⁻¹
  cancel : ∀ x : T, x⁻¹*x=1

variable {T : Type} [Exp T]
theorem h : IsMoufang (· * ·) (1:T) := Exp.loop
@[simp] theorem le (x : T) : 1*x=x := h.unitL _
@[simp] theorem re (x : T) : x*1=x := h.unitR _
@[simp] theorem sq (x : T) : x*x=x⁻¹ := Exp.sq _
@[simp] theorem il (x : T) : x⁻¹*x=1 := Exp.cancel _
@[simp] theorem ir (x : T) : x*x⁻¹=1 := by rw [← sq,h.flex,sq x,il]
@[simp] theorem iv (x : T) : x⁻¹⁻¹=x := (h.bijR x⁻¹).1 ((il _).trans (ir _).symm)
@[simp] theorem io : (1:T)⁻¹=1 := (sq _).symm.trans (le _)
@[simp] theorem cl (x y : T) : x⁻¹*(x*y) = y := h.invL _ _ _ (il x)
@[simp] theorem cr (x y : T) : x*(x⁻¹*y) = y := h.invL _ _ _ (ir x)
@[simp] theorem rl (x y : T) : y*x*x⁻¹ = y := h.invR _ _ _ (ir x)
@[simp] theorem rr (x y : T) : y*x⁻¹*x = y := h.invR _ _ _ (il x)
@[simp] theorem dbl (x y : T) : x*(x*y)=x⁻¹*y := by rw [← sq]; exact (h.altL x y).symm
@[simp] theorem dbr (x y : T) : y*x*x=y*x⁻¹ := by rw [← sq]; exact (h.altR x y).symm
@[simp] theorem im (x y : T) : (x*y)⁻¹=y⁻¹*x⁻¹ := by
  have g : x⁻¹=y*(x*y)⁻¹ := (rl (x*y) x⁻¹).symm.trans (congrArg (· * (x*y)⁻¹) (cl x y))
  exact (cl y (x*y)⁻¹).symm.trans (congrArg (y⁻¹ * ·) g.symm)

def core (x y : T) := (x*y⁻¹)*x
def S (x y : T) := (x⁻¹*y)*x⁻¹

theorem flip (x y : T) : core x y=core y x := by
  have e := congrArg (fun t : T => t*y) (sq (x*y⁻¹))
  rw [h.altL,rr,im,iv] at e
  exact e

theorem invCore (x y : T) : (core x y)⁻¹=S x y := by
  unfold core S
  rw [im,im,iv,h.flex]

theorem Scom (x y : T) : S x y=S y x := by rw [← invCore,flip,invCore]

theorem Sop (x y : T) : S x y = x⁻¹*(y*x⁻¹) := (h.flex ..).symm

theorem Sleft (x y z : T) : S x y * (x*z)=x⁻¹*(y*z) := by
  unfold S
  rw [h.bol,cl]

theorem Sright (x y z : T) : (z*x)*S x y=(z*y)*x⁻¹ := by
  rw [Sop]
  have d : (z*x)*(x⁻¹*(y*x⁻¹)) = ((z*x)*x⁻¹*y)*x⁻¹ := h.opposite.bol x⁻¹ y (z*x)
  rw [d,rl]

theorem coreL (x y z : T) : core (x*y) (x*z) = x*core y z := by
  let q := (x⁻¹*y)*z⁻¹
  have eq : S x q = (x*y)*(x*z)⁻¹ := by
    apply (h.bijR (x*z)).1
    change S x q * (x*z)= (x*y)*(x*z)⁻¹*(x*z)
    rw [Sleft,rr,rr,dbl,iv]
  unfold core
  rw [← eq,Sleft,show q*y = x⁻¹*(y*(z⁻¹*y)) from (h.opposite.bol y z⁻¹ x⁻¹).symm,dbl,iv,h.flex y]

theorem SL (x y z : T) : S (x*y) (x*z)=S y z * x⁻¹ := by
  rw [← invCore,coreL,im,invCore]

theorem SR (x y z : T) : S (y*x) (z*x)=x⁻¹*S y z := by
  rw [Sop,Sop y z]
  let opp : Exp T := {
    mul := fun a b => b*a
    one := (1:T)
    inv := fun a => a⁻¹
    loop := h.opposite
    sq := sq
    cancel := ir }
  exact @SL T opp x y z

theorem SS (x y z : T) : S (S x y) (S x z)=S x⁻¹ (S y z) := by
  change S (x⁻¹*y*x⁻¹) (x⁻¹*z*x⁻¹)=_
  rw [SR,SL,iv,h.flex]
  unfold S
  rw [iv]

inductive Cover (T : Type) where
  | X : T → Cover T
  | Y : T → Cover T
  | Z : T → Cover T
open Cover

def prod : Cover T → Cover T → Cover T
  | X x, X y => X (S x y)
  | X x, Y y => Y (x*y)
  | X x, Z y => Z (y*x)
  | Y x, X y => Y (y*x)
  | Y x, Y y => Z (S x y)
  | Y x, Z y => X (x*y)
  | Z x, X y => Z (x*y)
  | Z x, Y y => X (y*x)
  | Z x, Z y => Y (S x y)

def rev : Cover T → Cover T
  | X x => X x⁻¹
  | Y x => Z x⁻¹
  | Z x => Y x⁻¹

theorem revrev (x : Cover T) : rev (rev x)=x := by cases x <;> simp only [rev,iv]
theorem comm (x y : Cover T) : prod x y=prod y x := by
  cases x <;> cases y <;> simp only [prod,Scom]
theorem square (x : Cover T) : prod x x = rev x := by cases x <;> simp only [prod,rev,S,il,le]
theorem unit (x : Cover T) : prod (X 1) x=x := by cases x <;> simp [prod,S]
theorem cancel (x : Cover T) : prod (rev x) x=X 1 := by cases x <;> simp [prod,rev,S]
theorem sinv (x y : T) : S x⁻¹ (S x y)=y := by
  rw [Sop x⁻¹,iv,S,rr,cr]

theorem cinv (x y : Cover T) : prod (rev x) (prod x y)=y := by
  cases x <;> cases y <;> simp only [prod,rev,sinv,cl,rl]
theorem cmf (x y z : Cover T) :
    prod (prod x y) (prod x z)=prod (rev x) (prod y z) := by
  have E (a b c : T) : (a*b)*(c*a)=S a⁻¹ (b*c) := by rw [S,iv,h.mf]
  cases x <;> cases y <;> cases z <;> simp only [prod,rev,SS,SL,SR,Sleft,Sright,E]
theorem coverLoop : IsMoufang (prod (T:=T)) (X 1) := by
  have b (x : Cover T) : Function.Bijective (prod x) := by
    refine ⟨fun y z e => (cinv x y).symm.trans ((congrArg (prod (rev x)) e).trans (cinv x z)),
      fun y => ⟨prod (rev x) y,?_⟩⟩
    simpa only [revrev] using cinv (rev x) y
  refine ⟨unit,fun x => (comm ..).trans (unit x),b,?_,?_⟩
  · intro y
    rw [show (fun x => prod x y)=prod y from funext (fun x => comm ..)]
    exact b _
  · intro x y z
    have d := cmf x (X 1) (prod y z)
    rw [comm x (X 1),unit,unit] at d
    rw [comm z x,cmf,comm _ x,d]

instance coverLaws : CML.Laws (Cover T) where
  mul := prod
  one := X 1
  inv := rev
  loop := coverLoop
  comm := comm
  sq := square
  cancel := cancel

lemma cover_gen (s : Finset T)
    (gen : ∀ P : Set T, Subloop (· * ·) 1 P → (↑s : Set T) ⊆ P → ∀ x, x ∈ P) :
    ∃ F : Finset (Cover T), F.card = s.card + 1 ∧ CML.Gen (F:Set (Cover T)) := by
  classical
  refine ⟨insert (Y 1) (s.image X),?_,?_⟩
  · have fresh : Y 1 ∉ s.image X := by simp
    rw [Finset.card_insert_of_notMem fresh,Finset.card_image_of_injective _ (fun _ _ => X.inj)]
  intro P one m start
  change ∀ x y, P x → P y → P (prod x y) at m
  have y1 : P (Y 1) := start _ (by simp)
  have z1 : P (Z 1) := by simpa only [prod,S,io,le] using m _ _ y1 y1
  have upY (x : T) (hx : P (X x)) : P (Y x) := by
    simpa only [prod,re] using m _ _ hx y1
  have upZ (x : T) (hx : P (X x)) : P (Z x) := by
    simpa only [prod,le] using m _ _ hx z1
  have mul (x y : T) (hx : P (X x)) (hy : P (X y)) : P (X (x*y)) :=
    m _ _ (upY x hx) (upZ y hy)
  have clX : ∀ x : T, P (X x) := by
    apply gen {x | P (X x)}
    · refine ⟨one,?_⟩
      intro x hx y hy
      have hi : P (X x⁻¹) := by rw [← sq]; exact mul x x hx hx
      exact ⟨mul x y hx hy,⟨x⁻¹*y,mul _ _ hi hy,cr x y⟩,⟨y*x⁻¹,mul _ _ hy hi,rr x y⟩⟩
    · intro x hx
      exact start _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  rintro (x|x|x)
  · exact clX x
  · exact upY x (clX x)
  · exact upZ x (clX x)

lemma cover_fg (s : Finset T)
    (gen : ∀ P : Set T, Subloop (· * ·) 1 P → (↑s : Set T) ⊆ P → ∀ x, x ∈ P) :
    CML.FG (Cover T) := by
  obtain ⟨F,_,d⟩ := cover_gen s gen
  exact ⟨F,d⟩

omit [Exp T] in
theorem cover_card [Finite T] : Nat.card (Cover T) = 3 * Nat.card T := by
  let d : Cover T ≃ T ⊕ T ⊕ T := {
    toFun := fun x => match x with
      | X t => .inl t
      | Y t => .inr (.inl t)
      | Z t => .inr (.inr t)
    invFun := fun x => match x with
      | .inl t => X t
      | .inr (.inl t) => Y t
      | .inr (.inr t) => Z t
    left_inv := fun x => by cases x <;> rfl
    right_inv := by rintro (t|t|t) <;> rfl }
  rw [Nat.card_congr d,Nat.card_sum,Nat.card_sum]
  omega

theorem sandwichLoop : IsMoufang (S (T:=T)) 1 := by
  have b (x : T) : Function.Bijective (S x) := by
    refine ⟨fun y z e => (sinv x y).symm.trans ((congrArg (S x⁻¹) e).trans (sinv x z)),
      fun y => ⟨S x⁻¹ y,?_⟩⟩
    simpa only [iv] using sinv x⁻¹ y
  refine ⟨fun x => by simp [S],fun x => by simp [S],b,?_,?_⟩
  · intro y
    rw [show (fun x => S x y)=S y from funext (fun x => Scom ..)]
    exact b _
  · intro x y z
    exact X.inj (coverLoop.mf (X x) (X y) (X z))

#print axioms cover_fg
#print axioms coverLaws
end Doro.Three
end
