module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Logic.Equiv.List

/-!
# An infinite counterexample to Doro's conjecture
The identity is (0,0). Use named multiplication to distinguish the loop product
from exterior multiplication. See theorem_A at the end of the file.
-/
@[expose] public noncomputable section
namespace Doro
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev F := ZMod 3
abbrev V := ℕ →₀ F
abbrev E := ExteriorAlgebra F V
abbrev Q := V × E
def j (v : V) : E := ExteriorAlgebra.ι F v

lemma j_add (x y : V) : j (x+y) = j x + j y := map_add _ _ _
lemma j_zero : j 0 = 0 := map_zero _
lemma sq (x : V) : j x * j x = 0 := ExteriorAlgebra.ι_sq_zero x
lemma sqr (x : V) (w : E) : j x * (j x * w) = 0 := by
  rw [← mul_assoc, sq, zero_mul]
lemma swap (x y : V) : j x * j y = -(j y * j x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
lemma sw (x y : V) (w : E) : j x * (j y * w) = -(j y * (j x * w)) := by
  rw [← mul_assoc, swap x y, neg_mul, mul_assoc]
lemma twice (w : E) : w + w = -w := by
  have h : (1:F) + 1 = -1 := by decide
  simpa only [add_smul, one_smul, neg_smul] using congrArg (fun r : F => r • w) h

/-- Coordinate contractions of a form vanish outside a finite set. -/
def D (i : ℕ) : E →ₗ[F] E :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm F V)) (Finsupp.lapply i)

lemma contract (i : ℕ) (x : V) (u : E) :
    D i (j x * u) = x i • u - j x * D i u :=
  CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm F V))
    (Finsupp.lapply i) x u

lemma finiteSupport (u : E) : ∃ t : Finset ℕ, ∀ i ∉ t, D i u = 0 := by
  induction u using CliffordAlgebra.left_induction (0 : QuadraticForm F V) with
  | algebraMap r =>
    exact ⟨∅, fun i _ => CliffordAlgebra.contractLeft_algebraMap _ _ _⟩
  | add u v hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    refine ⟨s ∪ t, fun i hi => ?_⟩
    simp only [Finset.mem_union, not_or] at hi
    rw [map_add, hs i hi.1, ht i hi.2, zero_add]
  | ι_mul u x hu =>
    obtain ⟨s,hs⟩ := hu
    refine ⟨s ∪ x.support, fun i hi => ?_⟩
    simp only [Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hi
    change D i (j x * u) = 0
    rw [contract, hi.2, zero_smul, hs i hi.1, mul_zero, sub_zero]

theorem fresh {u : E} (hu : u ≠ 0) : ∃ x : V, j x * u ≠ 0 := by
  obtain ⟨t,ht⟩ := finiteSupport u
  obtain ⟨i,hi⟩ := t.exists_notMem
  refine ⟨Finsupp.single i 1, fun h => hu ?_⟩
  have e := congrArg (D i) h
  rw [contract, ht i hi, mul_zero, sub_zero, Finsupp.single_eq_same, one_smul, map_zero] at e
  exact e

def A (a x : V) : E := 1 + j x * (1 + j a)
def B (a x : V) : E := 1 + j x * (1 - j a)
def mul (a : V) (X Y : Q) : Q :=
  (X.1 + Y.1, A a Y.1 * X.2 + B a X.1 * Y.2 + j X.1 * j Y.1)

lemma tri (w : E) : (3:ℤ) • w = 0 := by
  rw [show (3:ℤ) = 1+1+1 by decide,add_smul,add_smul,one_smul,twice,neg_add_cancel]
lemma ntri (w : E) : (-3:ℤ) • w = 0 := by rw [neg_smul,tri,neg_zero]
def delta (a : V) (X Y Z : Q) : E :=
  -(j Y.1 * (j Z.1 * X.2)) + j X.1 * (j Z.1 * Y.2) -
  j X.1 * (j Y.1 * Z.2) + j a * (j X.1 * (j Y.1 * j Z.1))

lemma defect (a : V) (X Y Z : Q) :
    (mul a (mul a X Y) Z).2 - (mul a X (mul a Y Z)).2 = delta a X Y Z := by
  obtain ⟨x,u⟩ := X
  obtain ⟨y,v⟩ := Y
  obtain ⟨z,w⟩ := Z
  simp only [mul, A, B, delta, j_add, sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
    neg_mul, mul_neg, mul_assoc, sw a x, sw a y, sw a z, swap a y, swap a z,
    sw z x, sw z y, swap z y, sqr, mul_zero, neg_zero, neg_neg]
  rw [← sub_eq_zero]
  abel_nf
  simp only [ntri, tri, zero_add]

lemma j_neg (x : V) : j (-x) = -j x := map_neg _ _
lemma Ainv (a x : V) (u : E) : A a (-x) * (A a x * u) = u := by
  simp only [A,j_neg,add_mul,mul_add,one_mul,mul_one,neg_mul,mul_neg,
    mul_assoc,sw a x,sqr,mul_zero,neg_zero]
  abel
lemma Binv (a x : V) (u : E) : B a (-x) * (B a x * u) = u := by
  simp only [B,j_neg,sub_eq_add_neg,add_mul,mul_add,one_mul,mul_one,neg_mul,mul_neg,
    mul_assoc,sw a x,sqr,mul_zero,neg_zero]
  abel

theorem neutralL (a : V) (X : Q) : mul a 0 X = X := by
  rcases X with ⟨x,u⟩
  simp [mul, B, j_zero]
theorem neutralR (a : V) (X : Q) : mul a X 0 = X := by
  rcases X with ⟨x,u⟩
  simp [mul, A, j_zero]

theorem left_bij (a : V) (X : Q) : Function.Bijective (mul a X) := by
  rcases X with ⟨x,u⟩
  constructor
  · rintro ⟨y,v⟩ ⟨z,w⟩ h
    simp only [mul,Prod.mk.injEq,add_left_cancel_iff] at h
    obtain ⟨rfl,h⟩ := h
    rw [add_right_cancel_iff,add_left_cancel_iff] at h
    have e := congrArg (fun t => B a (-x) * t) h
    rw [Binv, Binv] at e
    rw [e]
  · rintro ⟨z,w⟩
    let y := z-x
    refine ⟨(y,B a (-x) * (w - j x * j y - A a y * u)), ?_⟩
    have e (t : E) : B a x * (B a (-x) * t) = t := by simpa only [neg_neg] using Binv a (-x) t
    simp only [mul, e, Prod.mk.injEq]
    exact ⟨add_sub_cancel _ _, by abel⟩

theorem right_bij (a : V) (Y : Q) : Function.Bijective (fun X => mul a X Y) := by
  rcases Y with ⟨y,v⟩
  constructor
  · rintro ⟨x,u⟩ ⟨z,w⟩ h
    simp only [mul,Prod.mk.injEq,add_right_cancel_iff] at h
    obtain ⟨rfl,h⟩ := h
    simp only [add_right_cancel_iff] at h
    have e := congrArg (fun t => A a (-y) * t) h
    rw [Ainv, Ainv] at e
    rw [e]
  · rintro ⟨z,w⟩
    let x := z-y
    refine ⟨(x,A a (-y) * (w - j x * j y - B a x * v)), ?_⟩
    have e (t : E) : A a y * (A a (-y) * t) = t := by simpa only [neg_neg] using Ainv a (-y) t
    simp only [mul, e, Prod.mk.injEq]
    exact ⟨sub_add_cancel _ _, by abel⟩

lemma transport (a : V) (X Y Z : Q) :
    delta a (mul a X Y) Z X = A a X.1 * delta a X Y Z := by
  obtain ⟨x,u⟩ := X
  obtain ⟨y,v⟩ := Y
  obtain ⟨z,w⟩ := Z
  simp only [mul, A, B, delta, j_add, sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
    neg_mul, mul_neg, mul_assoc, sw a x, sw a y, sw a z, swap a z,
    sw z x, sw z y, sw y x, swap z x,
    sq, sqr, mul_zero, neg_zero, neg_neg]
  abel

lemma right_diff (a : V) (U W X : Q) (h : U.1 = W.1) :
    (mul a U X).2 - (mul a W X).2 = A a X.1 * (U.2-W.2) := by
  simp only [mul, h, mul_sub]; abel

theorem moufang (a : V) (X Y Z : Q) :
    mul a (mul a X Y) (mul a Z X) = mul a (mul a X (mul a Y Z)) X := by
  apply Prod.ext
  · simp only [mul, add_assoc]
  · have h := defect a (mul a X Y) Z X
    rw [transport, ← defect, ← right_diff a _ _ X (by simp only [mul, add_assoc])] at h
    exact sub_right_inj.mp h

theorem cube (a : V) (X : Q) : mul a (mul a X X) X = 0 := by
  rcases X with ⟨x,u⟩
  have t : x+x+x = 0 := by
    have h : (1:F)+1+1 = 0 := by decide
    simpa only [add_smul, one_smul, zero_smul] using congrArg (fun r : F => r • x) h
  apply Prod.ext
  · exact t
  · simp only [mul,A,B,j_add,sub_eq_add_neg,add_mul,mul_add,one_mul,mul_one,neg_mul,mul_neg,
      mul_assoc,sw a x,sqr,sq,mul_zero,neg_zero,Prod.snd_zero]
    abel_nf
    simp only [show (6:ℤ) = 3+3 by decide,add_smul,tri,zero_add]

/-- The bijectivity conditions give both unique divisions. -/
structure IsMoufang {T : Type} (m : T → T → T) (e : T) : Prop where
  unitL : ∀ x, m e x = x
  unitR : ∀ x, m x e = x
  bijL : ∀ x, Function.Bijective (m x)
  bijR : ∀ y, Function.Bijective (fun x => m x y)
  mf : ∀ x y z, m (m x y) (m z x) = m (m x (m y z)) x

def Commutant {T : Type} (m : T → T → T) : Set T := {c | ∀ x, m c x = m x c}

/-- The left nucleus, as in Doro's conjecture. -/
def Nucleus {T : Type} (m : T → T → T) : Set T :=
  {u | ∀ x y, m (m u x) y = m u (m x y)}

/-- Normality via kernels. Only left cancellation and a unit in the target
    are needed, so this allows even more targets than loop homomorphisms. -/
def KernelOfMap {T : Type} (m : T → T → T) (S : Set T) : Prop :=
  ∃ (R : Type) (n : R → R → R) (e : R) (f : T → R),
    (∀ x, n e x = x) ∧ (∀ x, n x e = x) ∧ (∀ x, Function.Injective (n x)) ∧
    (∀ x y, f (m x y) = n (f x) (f y)) ∧ (∀ z, z ∈ S ↔ f z = e)

def Normal {T : Type} (m : T → T → T) (e : T) (S : Set T) : Prop :=
  ∃ (R : Type) (n : R → R → R) (i : R) (f : T → R),
    IsMoufang n i ∧ f e = i ∧ (∀ x y, f (m x y) = n (f x) (f y)) ∧
      (∀ z, z ∈ S ↔ f z = i)

theorem Normal.kernel {T : Type} {m : T → T → T} {e : T} {S : Set T}
    (h : Normal m e S) : KernelOfMap m S := by
  obtain ⟨R,n,i,f,L,_,p,k⟩ := h
  exact ⟨R,n,i,f,L.unitL,L.unitR,fun x => (L.bijL x).1,p,k⟩

theorem kernel_assoc {T : Type} {m : T → T → T} {S : Set T}
    (h : KernelOfMap m S) {c : T} (hc : c ∈ S) {x y t : T}
    (hxy : m (m c x) y = m (m c (m x y)) t) : t ∈ S := by
  obtain ⟨R,n,e,f,l,r,b,p,k⟩ := h
  have eq := congrArg f hxy
  simp only [p, (k c).mp hc, l] at eq
  exact (k t).mpr (b (n (f x) (f y)) (eq.symm.trans (r _).symm))


lemma annihilator {u : E} (h : ∀ x : V, j x * u = 0) : u = 0 := by
  by_contra q
  obtain ⟨x,hx⟩ := fresh q
  exact hx (h x)

theorem nucleus (a : V) : Nucleus (mul a) = {0} := by
  ext X
  rcases X with ⟨x,u⟩
  constructor
  · intro hn
    have d (Y Z : Q) : delta a (x,u) Y Z = 0 := by
      rw [← defect, hn, sub_self]
    have hx : j x = 0 := by
      apply annihilator
      intro z
      have h := d (0,1) (z,0)
      simp only [delta,j_zero,mul_zero,zero_mul,zero_add,add_zero,sub_zero,neg_zero,mul_one] at h
      rw [swap, h, neg_zero]
    have hu : u = 0 := by
      apply annihilator
      intro z
      apply annihilator
      intro y
      have h := d (y,0) (z,0)
      simpa only [delta,hx,mul_zero,zero_mul,zero_add,add_zero,sub_zero,neg_eq_zero] using h
    have : x = 0 := (ExteriorAlgebra.ι_eq_zero_iff (R:=F) x).mp hx
    rw [this,hu]
    exact Set.mem_singleton _
  · intro h
    change (x,u) = (0 : Q) at h
    rw [h]
    intro Y Z
    rw [neutralL,neutralL]

theorem commutes (a : V) : (a, (1:E)) ∈ Commutant (mul a) := by
  rintro ⟨y,v⟩
  apply Prod.ext
  · exact add_comm _ _
  · simp only [mul,A,B,add_mul,mul_add,sub_mul,mul_sub,mul_one,one_mul,
      sq,zero_mul,swap y a]
    abel

lemma test_comm (a : V) (t : E) (h : (0,t) ∈ Commutant (mul a)) :
    j a * t = 0 := by
  apply annihilator
  intro z
  have e := congrArg Prod.snd (h (z,0))
  simp only [mul,A,B,j_zero,mul_zero,zero_mul,add_zero,zero_add,
    add_mul,one_mul,mul_add,mul_sub,mul_one,mul_assoc] at e
  simp only [add_mul, neg_mul, mul_assoc, sub_eq_add_neg, add_left_cancel_iff] at e
  have ez := eq_neg_iff_add_eq_zero.mp e
  rw [twice,neg_eq_zero] at ez
  exact ez

/-- A nonzero triple product is obtained without calculating on a basis. -/
lemma triple (a : V) (ha : a ≠ 0) : ∃ x y : V, j a * (j x * j y) ≠ 0 := by
  have hn : j a ≠ 0 := fun h => ha ((ExteriorAlgebra.ι_eq_zero_iff (R:=F) a).mp h)
  obtain ⟨y,hy⟩ := fresh hn
  obtain ⟨x,hx⟩ := fresh hy
  refine ⟨x,y, ?_⟩
  rw [sw a x, swap a y, mul_neg,neg_neg]
  exact hx

lemma B_ann (a s : V) (t : E) (ht : j a * t = 0) : j a * (B a s * t) = 0 := by
  simp only [B,add_mul,one_mul,mul_assoc,sub_mul,mul_add,ht,sub_zero,sw a s,mul_zero,
    neg_zero,add_zero]

/-- Every a ≠ 0 produces a nonnormal commutant. -/
theorem not_kernel (a : V) (ha : a ≠ 0) : ¬ KernelOfMap (mul a) (Commutant (mul a)) := by
  intro hk
  obtain ⟨x,y,hxy⟩ := triple a ha
  let c : Q := (a,1)
  let X : Q := (x,0)
  let Y : Q := (y,0)
  let W := mul a c (mul a X Y)
  obtain ⟨⟨b,t⟩,ht⟩ := (left_bij a W).2 (mul a (mul a c X) Y)
  have hb : b = 0 := by
    have d := congrArg Prod.fst ht
    simpa only [W, mul, add_assoc, add_left_cancel_iff, add_eq_left] using d
  subst b
  have ht0 := test_comm a t (kernel_assoc hk (commutes a) ht.symm)
  have de := defect a c X Y
  rw [← ht] at de
  have d2 : B a W.1 * t = -(j x * j y) := by
    change (mul a W (0,t)).2 - W.2 = _ at de
    rw [show (mul a W (0,t)).2 = W.2 + B a W.1 * t by simp [mul,A,j_zero]] at de
    simp only [delta,c,X,Y,mul_one,mul_zero,add_zero,sub_zero,sqr,add_sub_cancel_left] at de
    exact de
  have h := B_ann a W.1 t ht0
  rw [d2, mul_neg,neg_eq_zero] at h
  exact hxy h

/-! Each finite set of vectors acts on a finite subspace containing 1.
Adding a vector x replaces U by U + j(x)U. -/
def Stable (S : Finset V) (U : Submodule F E) : Prop :=
  ∀ x ∈ S, ∀ u ∈ U, j x * u ∈ U

lemma stable_mono {S T : Finset V} {U : Submodule F E}
    (h : Stable T U) (le : S ⊆ T) : Stable S U := fun x hx => h x (le hx)

lemma finite_space (S : Finset V) :
    ∃ U : Submodule F E, (U : Set E).Finite ∧ (1:E) ∈ U ∧ Stable S U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.range (Algebra.linearMap F E), Set.finite_range _, ?_, ?_⟩
    · exact ⟨1, map_one (algebraMap F E)⟩
    · intro x hx; simp at hx
  | @insert x S _ ih =>
    obtain ⟨U,fin,unit,stab⟩ := ih
    let T := U.map (LinearMap.mulLeft F (j x))
    have inj (v : E) (hv : v ∈ U) : j x * v ∈ T := ⟨v,hv,rfl⟩
    refine ⟨U ⊔ T, ?_, Submodule.mem_sup_left unit, ?_⟩
    · have ft : (T : Set E).Finite := fin.image (LinearMap.mulLeft F (j x))
      apply ((fin.prod ft).image (fun p : E × E => p.1 + p.2)).subset
      intro r hr
      obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hr
      exact ⟨(u,v), ⟨hu,hv⟩, e⟩
    · intro y hy r hr
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
      rw [mul_add, LinearMap.mulLeft_apply]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [sqr,add_zero]
        exact Submodule.mem_sup_right (inj u hu)
      · rw [sw y x]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (stab y hy u hu))
          (Submodule.mem_sup_right (T.neg_mem (inj _ (stab y hy w hw))))

lemma supported (u : E) :
    ∃ S : Finset V, ∀ U : Submodule F E, (1:E) ∈ U → Stable S U → u ∈ U := by
  classical
  induction u using CliffordAlgebra.left_induction (0 : QuadraticForm F V) with
  | algebraMap r =>
    refine ⟨∅,fun U h _ => ?_⟩
    simpa only [Algebra.smul_def,mul_one] using U.smul_mem r h
  | add u v hu hv =>
    obtain ⟨S,hS⟩ := hu
    obtain ⟨T,hT⟩ := hv
    exact ⟨S ∪ T, fun U h s => U.add_mem
      (hS U h (stable_mono s Finset.subset_union_left))
      (hT U h (stable_mono s Finset.subset_union_right))⟩
  | ι_mul u x hu =>
    obtain ⟨S,hS⟩ := hu
    exact ⟨insert x S, fun U h s => s x (Finset.mem_insert_self _ _) u
      (hS U h (stable_mono s (Finset.subset_insert _ _)))⟩

theorem countableQ : Countable Q := by
  choose U fin unit stab using finite_space
  have count : (⋃ s, (U s : Set E)).Countable :=
    Set.countable_iUnion (fun s => (fin s).countable)
  have : Countable E := Set.countable_univ_iff.mp (count.mono (by
    intro u _
    obtain ⟨s,h⟩ := supported u
    exact Set.mem_iUnion.mpr ⟨s,h (U s) (unit s) (stab s)⟩))
  exact inferInstanceAs (Countable (V × E))

def acts (U : Submodule F E) : Set V := {x | ∀ w ∈ U, j x * w ∈ U}

lemma acts_j {U : Submodule F E} (unit : (1:E) ∈ U) {x : V} (h : x ∈ acts U) :
    j x ∈ U := by simpa only [mul_one] using h 1 unit

lemma block_closed (a : V) {U : Submodule F E} (unit : (1:E) ∈ U) (ha : a ∈ acts U)
    (X Y : Q) (hx : X ∈ (acts U ×ˢ (U : Set E))) (hy : Y ∈ (acts U ×ˢ (U : Set E))) :
    mul a X Y ∈ (acts U ×ˢ (U : Set E)) := by
  rcases X with ⟨x,u⟩
  rcases Y with ⟨y,v⟩
  change x ∈ acts U ∧ u ∈ U at hx
  change y ∈ acts U ∧ v ∈ U at hy
  constructor
  · intro w hw
    change j (x+y) * w ∈ U
    rw [j_add,add_mul]
    exact U.add_mem (hx.1 _ hw) (hy.1 _ hw)
  · change A a y * u + B a x * v + j x * j y ∈ U
    simp only [A,B,add_mul,sub_mul,one_mul,mul_assoc]
    exact U.add_mem (U.add_mem (U.add_mem hx.2 (hy.1 _ (U.add_mem hx.2 (ha _ hx.2))))
      (U.add_mem hy.2 (hx.1 _ (U.sub_mem hy.2 (ha _ hy.2))))) (hx.1 _ (acts_j unit hy.1))

/-- The subloop contains the identity and is closed under multiplication
    and both divisions, expressed as solvability inside the set. -/
def Subloop {T : Type} (m : T → T → T) (e : T) (S : Set T) : Prop :=
  e ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S,
    m x y ∈ S ∧ (∃ z ∈ S, m x z = y) ∧ (∃ z ∈ S, m z x = y)

def LocallyFinite {T : Type} (m : T → T → T) (e : T) : Prop :=
  ∀ s : Finset T, ∃ S : Set T, S.Finite ∧ (↑s : Set T) ⊆ S ∧ Subloop m e S

lemma restrict_surj {T : Type} {S : Set T} (fin : S.Finite) {f : T → T}
    (hi : Function.Injective f) (closed : ∀ x ∈ S, f x ∈ S) :
    ∀ y ∈ S, ∃ z ∈ S, f z = y := by
  let g : S → S := fun x => ⟨f x, closed x x.property⟩
  have ig : Function.Injective g := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have : Finite S := fin.to_subtype
  intro y hy
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective ig ⟨y,hy⟩
  exact ⟨z,z.property,congrArg Subtype.val hz⟩

theorem locallyFinite (a : V) : LocallyFinite (mul a) 0 := by
  classical
  intro s
  choose t cover using supported
  let T := insert a (s.biUnion (fun X => insert X.1 (t X.2)))
  obtain ⟨U,fin,unit,stab⟩ := finite_space T
  have ha : a ∈ acts U := stab a (Finset.mem_insert_self _ _)
  let S := acts U ×ˢ (U : Set E)
  have fS : S.Finite := by
    have ji : Function.Injective j := fun x y h => (ExteriorAlgebra.ι_inj F x y).mp h
    have fA : (acts U).Finite :=
      (fin.preimage ji.injOn).subset (fun _ hx => acts_j unit hx)
    exact fA.prod fin
  refine ⟨S, fS, ?_, ?_⟩
  · intro X hX
    have h : insert X.1 (t X.2) ⊆ T := by
      intro v hv
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨X,hX,hv⟩)
    exact ⟨stab X.1 (h (Finset.mem_insert_self _ _)),
      cover X.2 U unit (stable_mono stab ((Finset.subset_insert _ _).trans h))⟩
  · refine ⟨⟨?_,U.zero_mem⟩, ?_⟩
    · intro w _
      change j 0 * w ∈ U
      rw [j_zero,zero_mul]
      exact U.zero_mem
    · intro X hX Y hY
      have cl := block_closed a unit ha
      exact ⟨cl X Y hX hY,
        restrict_surj fS (left_bij a X).1 (fun z hz => cl X z hX hz) Y hY,
        restrict_surj fS (right_bij a X).1 (fun z hz => cl z X hz hX) Y hY⟩

theorem loopLaw (a : V) : IsMoufang (mul a) 0 :=
  ⟨neutralL a,neutralR a,left_bij a,right_bij a,moufang a⟩

/-- A countably infinite, locally finite counterexample of exponent three. -/
theorem theorem_A :
    ∃ (T : Type) (m : T → T → T) (e : T),
      Countable T ∧ Infinite T ∧ IsMoufang m e ∧ LocallyFinite m e ∧
      (∀ x, m (m x x) x = e) ∧ Nucleus m = {e} ∧ ¬ Normal m e (Commutant m) := by
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  have inf : Infinite Q := Infinite.of_injective (fun v : V => (v,(0:E)))
    (fun _ _ h => congrArg Prod.fst h)
  exact ⟨Q,mul a,0,countableQ,inf,loopLaw a,locallyFinite a,cube a,nucleus a,
    fun hn => not_kernel a ha hn.kernel⟩

def DoroConjecture : Prop :=
  ∀ (T : Type) (m : T → T → T) (e : T), IsMoufang m e →
    Nucleus m = {e} → Normal m e (Commutant m)

theorem doro_false : ¬ DoroConjecture := by
  obtain ⟨T,m,e,_,_,hm,_,_,hN,hC⟩ := theorem_A
  exact fun h => hC (h T m e hm hN)

#print axioms theorem_A
#print axioms doro_false
end Doro
end
