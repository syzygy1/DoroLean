module

public import NagyAxes
public import DoroPositive

/-! Induction by central quotients and lifting through an abelian kernel. -/
@[expose] public noncomputable section
namespace Doro.CML
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {T : Type} [Laws T]

open IsMoufang Subgroup Equiv

def Gen (S : Set T) : Prop :=
  ∀ P : T → Prop, P 1 → (∀ x y, P x → P y → P (x*y)) → (∀ x ∈ S, P x) → ∀ x, P x

def FG (T : Type) [Laws T] := ∃ S : Finset T, Gen (T:=T) S
def Good (T : Type) [Laws T] := ∃ k : ℕ, Nat.card (loop (T:=T)).G = 3^k

lemma lg_rg (x : T) : loop.lg x = loop.rg x :=
  Subtype.ext (Perm.ext (cm x))

lemma fg_group (h : FG T) : Group.FG (loop (T:=T)).G := by
  obtain ⟨S,hS⟩ := h
  let L := (loop (T:=T)).lg
  let K := Subgroup.closure (L '' (S:Set T))
  have p : ∀ t : T, L t ∈ K := by
    refine hS (fun t => L t ∈ K) ?_ ?_ (fun x hx => subset_closure ⟨x,hx,rfl⟩)
    · rw [show L 1 = 1 from loop.lg_e]
      exact K.one_mem
    · intro x y hx hy
      change loop.lg (x*y) ∈ K
      rw [loop.lg_mul,← lg_rg]
      exact K.mul_mem (K.mul_mem (K.mul_mem hx hx) hy) (K.inv_mem hx)
  refine Group.fg_iff.mpr ⟨_,?_,S.finite_toSet.image L⟩
  apply top_unique
  have g := (loop (T:=T)).gen_image (MonoidHom.id _) Function.surjective_id
  conv_lhs => rw [← g]
  apply (closure_le K).mpr
  rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · exact p x
  · change loop.rg x ∈ K
    rw [← lg_rg]; exact p x

variable {U : Type} [Laws U]

structure Red (f : T → U) : Prop where
  onto : Function.Surjective f
  unit : f 1 = 1
  mul : ∀ x y, f (x*y) = f x * f y
  up : FG T → Good U → Good T

lemma Red.ma {f : T → U} (h : Red f) (x y z : T) :
    f (a x y z) = a (f x) (f y) (f z) := by
  have j (x : T) : f x⁻¹ = (f x)⁻¹ := by rw [← sq,h.mul,sq]
  simp only [a,h.mul,j]

lemma Red.gen {f : T → U} (h : Red f) {S : Set T} (g : Gen S) : Gen (f '' S) := by
  intro P one mul seeds u
  obtain ⟨x,rfl⟩ := h.onto u
  exact g (fun t => P (f t)) (by rw [h.unit]; exact one)
    (fun x y hx hy => by rw [h.mul]; exact mul _ _ hx hy) (fun y hy => seeds _ ⟨y,hy,rfl⟩) x

lemma Red.fg {f : T → U} (h : Red f) (g : FG T) : FG U := by
  classical
  obtain ⟨S,hs⟩ := g
  exact ⟨S.image f,by rw [Finset.coe_image]; exact h.gen hs⟩

lemma Red.comp {V : Type} [Laws V] {f : T → U} {g : U → V} (b : Red g) (d : Red f) :
    Red (g ∘ f) :=
  ⟨b.onto.comp d.onto,by simp only [Function.comp_apply,d.unit,b.unit],
   fun x y => by simp only [Function.comp_apply,d.mul,b.mul],
   fun fg good => d.up fg (b.up (d.fg fg) good)⟩

lemma Red.safe {f : T → U} (d : Red f) {b c w : T} (h : Safe b c w) :
    Safe (f b) (f c) (f w) := by
  refine ⟨by rw [← d.ma,h.1,d.unit],?_⟩
  intro u
  obtain ⟨x,rfl⟩ := d.onto u
  rw [← d.ma,← d.ma,h.2,d.unit]

theorem trivial_good (T : Type) [Laws T] (h : ∀ x : T, x=1) : Good T := by
  have : Subsingleton T := ⟨fun x y => (h x).trans (h y).symm⟩
  have : Subsingleton (loop (T:=T)).G := ⟨fun x y =>
    Subtype.ext (Perm.ext (fun _ => Subsingleton.elim _ _))⟩
  exact ⟨0,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩⟩

theorem up_center (f : T → U) (s : Function.Surjective f)
    (d : ∀ x y, f (x*y) = f x * f y)
    (ker : ∀ x, f x = 1 ↔ x ∈ loopCenter (· * ·)) (fg : FG T) (good : Good U) : Good T := by
  obtain ⟨φ,act,onto⟩ := (loop (T:=T)).descent (loop (T:=U)) f s d
  have := fg_group fg
  obtain ⟨n,hn⟩ := good
  have idx : φ.ker.index = 3^n := by
    rw [index_ker,MonoidHom.range_eq_top.mpr onto,Nat.card_congr Subgroup.topEquiv.toEquiv,hn]
  have : φ.ker.FiniteIndex := ⟨by rw [idx]; positivity⟩
  have : Group.FG φ.ker := fg_of_index_ne_zero _
  let M := (loop (T:=T)).G
  have fiber (g : φ.ker) (x : T) :
      ∃ z ∈ loopCenter (· * ·), g.val.val x = z*x := by
    refine ⟨x⁻¹*g.val.val x,(ker _).mp ?_,by symm; rw [cm,cr]⟩
    rw [d,act,MonoidHom.mem_ker.mp g.property]
    change f x⁻¹*f x=1
    rw [← d,il,(ker 1).mpr]
    exact ⟨fun y z => by change 1*y*z=1*(y*z); rw [le,le],cm _⟩
  have commute (g : φ.ker) (z : T) (hz : z ∈ loopCenter (· * ·)) (x : T) :
      g.val.val (z*x) = z*g.val.val x :=
    congrArg (fun w : M => w.val x)
      (mem_center_iff.mp (loop.central_translation hz) g.val)
  have cube (g : φ.ker) : g^3=1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro x
    obtain ⟨z,hz,hg⟩ := fiber g x
    change g.val.val (g.val.val (g.val.val x)) = x
    rw [hg,commute g z hz,commute g z hz,hg,commute g z hz,hg,dbl,cl]
  have cent : center φ.ker = ⊤ := by
    apply top_unique
    intro g _
    apply mem_center_iff.mpr
    intro b
    apply Subtype.ext
    apply Subtype.ext
    apply Perm.ext
    intro x
    obtain ⟨z,hz,hg⟩ := fiber g x
    obtain ⟨y,hy,hb⟩ := fiber b x
    change b.val.val (g.val.val x) = g.val.val (b.val.val x)
    rw [hg,hb,commute b z hz,commute g y hy,hg,hb]
    exact ((show z*y*x=z*(y*x) from hz.1 _ _).symm.trans
      (by rw [cm z y]; exact hy.1 _ _))
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG φ.ker)
  obtain ⟨_,p⟩ := finite_three gen fin (fun x _ => cube x) ⟨0,by rw [cent,index_top,pow_zero]⟩
  obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp p
  exact ⟨j+n,by rw [← φ.ker.card_mul_index,hj,idx,pow_add]⟩

lemma center_step (T : Type) [Laws T] :
    ∃ (U : Type) (_ : Laws U) (f : T → U), Red f ∧
      ∀ z, (∀ x y, a x y z=1) → f z = 1 := by
  let q := (loop (T:=T)).cq
  let : Laws q.U := {
    mul := q.n
    one := q.i
    inv := fun x => q.n x x
    loop := q.loop
    comm := by
      intro x y
      obtain ⟨x,rfl⟩ := q.surj x
      obtain ⟨y,rfl⟩ := q.surj y
      change q.n (q.f x) (q.f y) = q.n (q.f y) (q.f x)
      rw [← q.prod,← q.prod,cm x y]
    sq := fun _ => rfl
    cancel := by
      intro x
      obtain ⟨x,rfl⟩ := q.surj x
      change q.n (q.n (q.f x) (q.f x)) (q.f x)=q.i
      rw [← q.prod,← q.prod,sq x,il x]; exact q.unit }
  refine ⟨q.U,inferInstance,q.f,⟨q.surj,q.unit,q.prod,up_center q.f q.surj q.prod q.ker⟩,?_⟩
  intro z h
  exact (q.ker z).mpr ⟨fun x y => (assoc ..).mp (by rw [cyc z,h]),cm z⟩

lemma Gen.test {S : Set T} (g : Gen S) (b c : T) (h : ∀ s ∈ S, a b c s=1) :
    ∀ x, a b c x=1 :=
  g (fun t => a b c t=1) (ao'' ..) (fun _ _ => killMul) h

lemma Gen.moved {S : Set T} {F : Finset T} (g : Gen (S ∪ (F:Set T))) (x : T)
    (w : T) (hw : w ∈ S ∨ w = 1) [DecidableEq T] :
    Gen (insert (x*w) S ∪ (F.erase x : Set T)) := by
  intro P one mul seeds
  apply g P one mul
  have s (y : T) (hy : y ∈ S) : P y := seeds _ (Or.inl (Set.mem_insert_of_mem _ hy))
  rintro y (hy|hy)
  · exact s _ hy
  by_cases d : y=x
  · subst y
    have pw : P w := hw.elim (s w) (fun e => e.symm ▸ one)
    have pxw := seeds (x*w) (Or.inl (Set.mem_insert _ _))
    simpa only [sq w,cm x w,cl] using mul _ _ (mul _ _ pw pw) pxw
  exact seeds _ (Or.inr (Finset.mem_erase.mpr ⟨d,hy⟩))

lemma Red.gen_union {f : T → U} (d : Red f) {S : Set T} {F : Finset T}
    (g : Gen (S ∪ (F:Set T))) [DecidableEq U] :
    Gen ((f '' S) ∪ (F.image f : Set U)) := by
  rw [Finset.coe_image,← Set.image_union]
  exact d.gen g

/-- All pairs with at most n remaining generators vanish in a common quotient.
Finiteness and 3-power order of its multiplication group lift back along the map. -/
theorem collapse (n : ℕ) (T : Type) [Laws T] :
    ∃ (U : Type) (_ : Laws U) (f : T → U), Red f ∧
    ∀ (S : Set T) (F : Finset T), F.card ≤ n → Gen (S ∪ (F:Set T)) →
      ∀ b c, (∀ w ∈ S, Safe b c w) → ∀ t, f (a b c t)=1 := by
  classical
  induction n generalizing T with
  | zero =>
    refine ⟨T,inferInstance,id,⟨Function.surjective_id,rfl,fun _ _ => rfl,fun _ h => h⟩,?_⟩
    intro S F sz gen b c h t
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero sz)
    subst F
    simp only [Finset.coe_empty,Set.union_empty] at gen
    exact gen.test b c (fun w hw => (h w hw).1) t
  | succ n ih =>
    obtain ⟨U,lu,f,df,ip⟩ := ih T
    obtain ⟨V,lv,g,dg,iq⟩ := ih U
    obtain ⟨W,lw,k,dk,kill⟩ := center_step V
    have d := dg.comp df
    refine ⟨W,lw,k ∘ g ∘ f,dk.comp d,?_⟩
    intro S F sz gen b c h
    apply gen (fun t => (k ∘ g ∘ f) (a b c t)=1)
    · simp only [ao'',(dk.comp d).unit]
    · intro x y hx hy
      rw [(dk.comp d).ma] at hx hy ⊢
      rw [(dk.comp d).mul]
      exact killMul hx hy
    rintro x (hx|hx)
    · rw [(h x hx).1,(dk.comp d).unit]
    have small : (F.erase x).card ≤ n :=
      Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hx).trans_le sz)
    have orth (w : T) (hw : w ∈ S ∨ w=1) :
        Orth (a (f b) (f c) (f (x*w))) (f (x*w)) := by
      intro t
      obtain ⟨t,rfl⟩ := df.onto t
      rw [← df.ma,← df.ma]
      apply ip _ _ small (gen.moved x w hw)
      rintro s (rfl|hs)
      · exact safe_new ..
      · exact safe_next (h _ hs) _
    have ox := orth 1 (Or.inr rfl)
    rw [re] at ox
    have wide (s : U) (hs : s ∈ f '' insert x S) :
        Orth (f (a b c x)) s := by
      rw [df.ma]
      obtain ⟨w,hw,rfl⟩ := hs
      rcases hw with rfl|hw
      · exact ox
      have ow := orth w (Or.inl hw)
      rw [df.mul] at ow
      exact gain (df.safe (h _ hw)) ox ow
    have gm := gen.moved x 1 (Or.inr rfl)
    rw [re] at gm
    change k (g (f (a b c x)))=1
    apply kill
    intro y z
    obtain ⟨y,rfl⟩ := dg.onto y
    obtain ⟨z,rfl⟩ := dg.onto z
    rw [← cyc (g _),← dg.ma]
    exact iq _ _ (Finset.card_image_le.trans small) (df.gen_union gm) _ y
      (fun s hs => safe_orth (wide s hs) y) z

/-- Finitely generated commutative Moufang loops of exponent dividing three
have finite multiplication group of 3-power order. -/
theorem finite_mlt (T : Type) [Laws T] (fg : FG T) : Good T := by
  obtain ⟨F,gen⟩ := fg
  obtain ⟨U,lu,f,d,h⟩ := collapse F.card T
  have vanish (x y z : U) : a x y z=1 := by
    obtain ⟨x,rfl⟩ := d.onto x
    obtain ⟨y,rfl⟩ := d.onto y
    obtain ⟨z,rfl⟩ := d.onto z
    rw [← d.ma]
    exact h ∅ F le_rfl (by rwa [Set.empty_union]) x y (fun _ hw => False.elim hw) z
  obtain ⟨V,lv,g,dd,kill⟩ := center_step U
  have trivial (z : V) : z=1 := by
    obtain ⟨z,rfl⟩ := dd.onto z
    exact kill z (fun x y => vanish x y z)
  exact (dd.comp d).up ⟨F,gen⟩ (trivial_good V trivial)

#print axioms finite_mlt
end Doro.CML
end
