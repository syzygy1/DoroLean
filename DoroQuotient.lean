module

public import DoroGroup

@[expose] public noncomputable section
namespace Doro.IsMoufang
open Subgroup Equiv
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {T U : Type} {m : T → T → T} {e : T}

def lg (h : IsMoufang m e) (x : T) : h.G :=
  ⟨h.L x, subset_closure (Or.inl ⟨x,rfl⟩)⟩

def rg (h : IsMoufang m e) (x : T) : h.G :=
  ⟨h.R x, subset_closure (Or.inr ⟨x,rfl⟩)⟩

lemma lg_e (h : IsMoufang m e) : h.lg e = 1 :=
  Subtype.ext (Perm.ext h.unitL)
lemma rg_e (h : IsMoufang m e) : h.rg e = 1 :=
  Subtype.ext (Perm.ext h.unitR)

lemma central_perm (h : IsMoufang m e) (g : h.G) (hg : g ∈ center h.G) :
    g.val e ∈ Nucleus m ∧ g.val e ∈ Commutant m ∧ ∀ x, g.val x = m (g.val e) x := by
  have hr (x y : T) : m (g.val x) y = g.val (m x y) :=
    congrArg (fun w : h.G => w.val x) (mem_center_iff.mp hg (h.rg y))
  have hl (x : T) : m x (g.val e) = g.val (m x e) :=
    congrArg (fun w : h.G => w.val e) (mem_center_iff.mp hg (h.lg x))
  have d (x : T) : g.val x = m (g.val e) x := by rw [hr,h.unitL]
  refine ⟨fun x y => ?_,fun x => ?_,d⟩
  · rw [← d,hr,d]
  · rw [hl,h.unitR,d x]

def N (h : IsMoufang m e) : Subgroup h.G :=
  normalClosure {g | ∃ x, g = h.lg (third m x) ∨ g = h.rg (third m x)}

instance nNormal (h : IsMoufang m e) : h.N.Normal := by unfold N; infer_instance

lemma centralizes_N (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) :
    ∀ v ∈ h.N, Commute (h.rg c) v := by
  apply comm_closure
  intro g hg
  obtain ⟨u,⟨x,hx⟩,hu⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨r,rfl⟩ := isConj_iff.mp hu
  rcases hx with rfl | rfl
  · exact Subtype.ext (h.centralizes_conjL hc r.property x).eq
  · exact Subtype.ext (h.centralizes_conjR hc r.property x).eq

lemma cube_center (h : IsMoufang m e) {c : T} (hc : c ∈ Commutant m) :
    h.rg c ^ 3 ∈ center h.G := by
  have d := (h.lemma_one hc).2.2.1
  rw [h.commLR hc] at d
  exact mem_center_iff.mpr (fun z => Subtype.ext (d z z.property).symm.eq)

theorem centerless_of_index (h : IsMoufang m e) (idx : ∃ k : ℕ, h.N.index = 3^k)
    (z : ∀ t, t ∈ Nucleus m → t ∈ Commutant m → t = e) : Commutant m = {e} := by
  have cz : ∀ g ∈ center h.G, g = 1 := by
    intro g hg
    obtain ⟨a,b,c⟩ := h.central_perm g hg
    exact Subtype.ext (Perm.ext fun x => (c x).trans (by rw [z _ a b,h.unitL]; rfl))
  ext c
  constructor
  · intro hc
    have d := trivial_of_cube h.N idx cz (h.rg c) (cz _ (h.cube_center hc)) (h.centralizes_N hc)
    exact (h.unitL c).symm.trans (congrArg (fun w : h.G => w.val e) d)
  · rintro (rfl : c = e)
    exact fun x => (h.unitL x).trans (h.unitR x).symm

lemma quotient_loop (h : IsMoufang m e) (f : T → U) (s : Function.Surjective f)
    (p : ∀ x y a b, f x = f a → f y = f b → f (m x y) = f (m a b)) :
    ∃ n : U → U → U, IsMoufang n (f e) ∧ ∀ x y, f (m x y) = n (f x) (f y) := by
  obtain ⟨g,hg⟩ := s.hasRightInverse
  let n (x y : U) := f (m (g x) (g y))
  have d (x y : T) : f (m x y) = n (f x) (f y) := p _ _ _ _ (hg _).symm (hg _).symm
  refine ⟨n,⟨?_,?_,?_,?_,?_⟩,d⟩
  · intro x
    obtain ⟨x,rfl⟩ := s x
    rw [← d,h.unitL]
  · intro x
    obtain ⟨x,rfl⟩ := s x
    rw [← d,h.unitR]
  · intro x
    obtain ⟨x,rfl⟩ := s x
    constructor
    · intro a b eq
      obtain ⟨y,hy⟩ := (h.bijR x).2 e
      obtain ⟨a,rfl⟩ := s a
      obtain ⟨b,rfl⟩ := s b
      rw [← d x a,← d x b] at eq
      have u := congrArg (n (f y)) eq
      rwa [← d,← d,h.invL y x a hy,h.invL y x b hy] at u
    · intro a
      obtain ⟨a,rfl⟩ := s a
      obtain ⟨b,rfl⟩ := (h.bijL x).2 a
      exact ⟨f b,(d x b).symm⟩
  · intro x
    obtain ⟨x,rfl⟩ := s x
    constructor
    · intro a b eq
      obtain ⟨y,hy⟩ := (h.bijL x).2 e
      obtain ⟨a,rfl⟩ := s a
      obtain ⟨b,rfl⟩ := s b
      change n (f a) (f x) = n (f b) (f x) at eq
      rw [← d a x,← d b x] at eq
      have u := congrArg (fun t => n t (f y)) eq
      rwa [← d,← d,h.invR y x a hy,h.invR y x b hy] at u
    · intro a
      obtain ⟨a,rfl⟩ := s a
      obtain ⟨b,rfl⟩ := (h.bijR x).2 a
      exact ⟨f b,(d b x).symm⟩
  · intro a b c
    obtain ⟨a,rfl⟩ := s a
    obtain ⟨b,rfl⟩ := s b
    obtain ⟨c,rfl⟩ := s c
    simp only [← d,h.mf]

variable {n : U → U → U} {i : U}

lemma lift_strong (h : IsMoufang m e) {g : Perm T} (hg : g ∈ h.G) :
    ∃ a b : h.G, AutoT m a.val b.val g := by
  induction hg using closure_induction with
  | mem f hf =>
    rcases hf with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨h.rg x * h.lg x,(h.lg x)⁻¹,h.leftLift x⟩
    · exact ⟨(h.rg x)⁻¹,h.rg x * h.lg x,h.rightLift x⟩
  | one => exact ⟨1,1,fun _ _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,t⟩ := hx
    obtain ⟨c,d,t'⟩ := hy
    exact ⟨a*c,b*d,t.comp t'⟩
  | inv x _ hx =>
    obtain ⟨a,b,t⟩ := hx
    exact ⟨a⁻¹,b⁻¹,t.inv⟩

lemma descends (h : IsMoufang m e) (l : IsMoufang n i) (f : T → U)
    (d : ∀ x y, f (m x y) = n (f x) (f y)) {g : Perm T} (hg : g ∈ h.G) :
    ∃ a : l.G, ∀ x, f (g x) = a.val (f x) := by
  induction hg using closure_induction with
  | mem g hg =>
    rcases hg with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨l.lg (f x),d x⟩
    · exact ⟨l.rg (f x),fun y => d y x⟩
  | one => exact ⟨1,fun _ => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,t⟩ := hx
    obtain ⟨b,t'⟩ := hy
    exact ⟨a*b,fun z => (t _).trans (congrArg a.val (t' z))⟩
  | inv x _ hx =>
    obtain ⟨a,t⟩ := hx
    refine ⟨a⁻¹,fun z => a.val.injective ?_⟩
    change a.val (f (x⁻¹ z)) = a.val (a.val⁻¹ (f z))
    rw [← t]
    simp only [Perm.inv_def, Equiv.apply_symm_apply]

theorem descent (h : IsMoufang m e) (l : IsMoufang n i) (f : T → U)
    (s : Function.Surjective f) (d : ∀ x y, f (m x y) = n (f x) (f y)) :
    ∃ φ : h.G →* l.G, (∀ g : h.G, ∀ x, f (g.val x) = (φ g).val (f x)) ∧
      Function.Surjective φ := by
  choose v hv using (fun g : h.G => h.descends l f d g.property)
  have extf (a b : l.G) (t : ∀ x, a.val (f x) = b.val (f x)) : a = b := by
    apply Subtype.ext
    apply Perm.ext
    intro x
    obtain ⟨y,rfl⟩ := s x
    exact t y
  let φ : h.G →* l.G := {
    toFun := v
    map_one' := extf _ _ fun x => (hv 1 x).symm
    map_mul' := fun a b => extf _ _ fun x =>
      (hv (a*b) x).symm.trans ((hv a _).trans (congrArg (v a).val (hv b x))) }
  refine ⟨φ,hv,?_⟩
  intro g
  suffices z : g.val ∈ (l.G.subtype.comp φ).range by
    obtain ⟨u,hu⟩ := z
    exact ⟨u,Subtype.ext hu⟩
  apply (show l.G ≤ (l.G.subtype.comp φ).range from ?_) g.property
  apply (closure_le _).mpr
  rintro a (⟨y,rfl⟩ | ⟨y,rfl⟩)
  · obtain ⟨x,rfl⟩ := s y
    exact ⟨h.lg x,congrArg Subtype.val (extf (v (h.lg x)) (l.lg (f x))
      (fun z => (hv (h.lg x) z).symm.trans (d x z)))⟩
  · obtain ⟨x,rfl⟩ := s y
    exact ⟨h.rg x,congrArg Subtype.val (extf (v (h.rg x)) (l.rg (f x))
      (fun z => (hv (h.rg x) z).symm.trans (d z x)))⟩

def triples (h : IsMoufang m e) : Subgroup (h.G × h.G × h.G) where
  carrier := {t | AutoT m t.2.1.val t.2.2.val t.1.val}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb => AutoT.comp (A:=a.2.1.val) (B:=a.2.2.val) (H:=a.1.val)
    (A':=b.2.1.val) (B':=b.2.2.val) (H':=b.1.val) ha hb
  inv_mem' := fun {a} ha => AutoT.inv (A:=a.2.1.val) (B:=a.2.2.val) (H:=a.1.val) ha

variable {P : Type} [Group P]

lemma gen_image (h : IsMoufang m e) (π : h.G →* P) (s : Function.Surjective π) :
    closure (Set.range (π ∘ h.lg) ∪ Set.range (π ∘ h.rg)) = ⊤ := by
  let S := Set.range h.L ∪ Set.range h.R
  have t : closure (h.G.subtype ⁻¹' S) = ⊤ := closure_preimage_eq_top S
  apply top_unique
  conv_lhs => rw [← MonoidHom.range_eq_top.mpr s,MonoidHom.range_eq_map,← t,MonoidHom.map_closure]
  apply closure_mono
  rintro _ ⟨g,hg,rfl⟩
  rcases (show g.val ∈ S from hg) with ⟨x,hx⟩ | ⟨x,hx⟩
  · exact Or.inl ⟨x,congrArg π (Subtype.ext hx)⟩
  · exact Or.inr ⟨x,congrArg π (Subtype.ext hx)⟩

lemma kernel_center (h : IsMoufang m e) (π : h.G →* P) (s : Function.Surjective π)
    {a b g : h.G} (t : AutoT m a.val b.val g.val)
    (u : ∀ x, π (h.lg (a.val x)) = π (h.lg x))
    (v : ∀ x, π (h.rg (b.val x)) = π (h.rg x)) : π g ∈ center P := by
  have dl (x : T) : g * h.lg x = h.lg (a.val x) * b := Subtype.ext (Perm.ext fun y => (t x y).symm)
  have dr (x : T) : g * h.rg x = h.rg (b.val x) * a := Subtype.ext (Perm.ext fun y => (t y x).symm)
  have ua : π g = π a := by
    have d := congrArg π (dr e)
    rwa [h.rg_e,mul_one,map_mul,v,h.rg_e,map_one,one_mul] at d
  have ub : π g = π b := by
    have d := congrArg π (dl e)
    rwa [h.lg_e,mul_one,map_mul,u,h.lg_e,map_one,one_mul] at d
  apply mem_center_iff.mpr
  intro y
  have hy : y ∈ closure (Set.range (π ∘ h.lg) ∪ Set.range (π ∘ h.rg)) := by
    rw [h.gen_image π s]; exact mem_top _
  suffices d : Commute (π g) y from d.symm.eq
  refine comm_closure ?_ y hy
  rintro z (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · change π g * π (h.lg x) = π (h.lg x) * π g
    rw [← map_mul,dl,map_mul,u,ub]
  · change π g * π (h.rg x) = π (h.rg x) * π g
    rw [← map_mul,dr,map_mul,v,ua]

lemma central_index (h : IsMoufang m e) (π : h.G →* P) (s : Function.Surjective π)
    (l : IsMoufang n i) (f : T → U) (fs : Function.Surjective f)
    (d : ∀ x y, f (m x y) = n (f x) (f y))
    (df : ∀ x y, f x = f y → π (h.lg x) = π (h.lg y) ∧ π (h.rg x) = π (h.rg y))
    (card : ∃ k : ℕ, Nat.card l.G = 3^k) : ∃ k : ℕ, (center P).index = 3^k := by
  obtain ⟨φ,hφ,_⟩ := h.descent l f fs d
  let pr : h.triples →* P := {
    toFun := fun t => π t.val.1
    map_one' := map_one π
    map_mul' := fun a b => map_mul π a.val.1 b.val.1 }
  let two : h.triples →* l.G × l.G := {
    toFun := fun t => (φ t.val.2.1,φ t.val.2.2)
    map_one' := Prod.ext (map_one φ) (map_one φ)
    map_mul' := fun a b => Prod.ext (map_mul φ a.val.2.1 b.val.2.1) (map_mul φ a.val.2.2 b.val.2.2) }
  have ps : Function.Surjective pr := by
    intro p
    obtain ⟨g,rfl⟩ := s p
    obtain ⟨a,b,t⟩ := h.lift_strong g.property
    exact ⟨⟨(g,a,b),t⟩,rfl⟩
  have sub : two.ker ≤ (center P).comap pr := by
    intro t ht
    have ha : φ t.val.2.1 = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp ht)
    have hb : φ t.val.2.2 = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp ht)
    apply h.kernel_center π s (a:=t.val.2.1) (b:=t.val.2.2) (g:=t.val.1) t.property
    · intro x
      exact (df _ x (by rw [hφ,ha]; rfl)).1
    · intro x
      exact (df _ x (by rw [hφ,hb]; rfl)).2
  obtain ⟨k,hk⟩ := card
  have hd := index_dvd_of_le sub
  rw [index_comap_of_surjective _ ps,index_ker] at hd
  have dd := hd.trans (card_subgroup_dvd_card two.range)
  rw [Nat.card_prod,hk,← pow_add] at dd
  exact index_of_dvd dd


lemma lg_mul (h : IsMoufang m e) (x y : T) :
    h.lg (m x y) = h.rg x * h.lg x * h.lg y * (h.rg x)⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr (Subtype.ext (Perm.ext (fun z => h.mf x y z)))

lemma rg_mul (h : IsMoufang m e) (x y : T) :
    h.rg (m x y) = h.rg y * h.lg y * h.rg x * (h.lg y)⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr (Subtype.ext (Perm.ext (fun z => h.mf y z x)))

/-- The only external exponent-three input needed in the positive result.
The multiplication group of each exponent-dividing-three image has order a power of 3. -/
def Exp3Input (m : T → T → T) : Prop :=
  ∀ (U : Type) (n : U → U → U) (i : U) (l : IsMoufang n i) (f : T → U),
    Function.Surjective f → (∀ x y, f (m x y) = n (f x) (f y)) →
      (∀ x, third n x = i) → ∃ k : ℕ, Nat.card l.G = 3^k

lemma quotient_three (h : IsMoufang m e) (input : Exp3Input m) (π : h.G →* P)
    (s : Function.Surjective π)
    (kill : ∀ x, π (h.lg (third m x)) = 1 ∧ π (h.rg (third m x)) = 1) :
    ∃ k : ℕ, Nat.card P = 3^k := by
  let pair := fun x => (π (h.lg x),π (h.rg x))
  let f := Set.rangeFactorization pair
  have fs : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have df (x y : T) (eq : f x = f y) :
      π (h.lg x) = π (h.lg y) ∧ π (h.rg x) = π (h.rg y) :=
    ⟨congrArg (fun z : Set.range pair => z.val.1) eq,congrArg (fun z : Set.range pair => z.val.2) eq⟩
  have comp (x y a b : T) (ha : f x = f a) (hb : f y = f b) : f (m x y) = f (m a b) := by
    obtain ⟨la,ra⟩ := df _ _ ha
    obtain ⟨lb,rb⟩ := df _ _ hb
    apply Subtype.ext
    change pair (m x y) = pair (m a b)
    simp only [pair,h.lg_mul,h.rg_mul,map_mul,map_inv,la,ra,lb,rb]
  obtain ⟨n,l,d⟩ := h.quotient_loop f fs comp
  have cub (u : Set.range pair) : third n u = f e := by
    obtain ⟨x,rfl⟩ := fs u
    rw [third,← d,← d]
    apply Subtype.ext
    change pair (third m x) = pair e
    simp only [pair,(kill x).1,(kill x).2,h.lg_e,h.rg_e,map_one]
  obtain ⟨k,hk⟩ := input _ n _ l f fs d cub
  have : Finite l.G := Nat.finite_of_card_ne_zero (by rw [hk]; positivity)
  have : Finite (Set.range pair) := by
    apply Finite.of_injective l.lg
    intro x y heq
    have dt : n x (f e) = n y (f e) := congrArg (fun g : l.G => g.val (f e)) heq
    rwa [l.unitR,l.unitR] at dt
  have fin : (Set.range (π ∘ h.lg) ∪ Set.range (π ∘ h.rg)).Finite := by
    apply ((Set.finite_range (fun z : Set.range pair => z.val.1)).union
      (Set.finite_range (fun z : Set.range pair => z.val.2))).subset
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact Or.inl ⟨f x,rfl⟩
    · exact Or.inr ⟨f x,rfl⟩
  have cp : ∀ z ∈ Set.range (π ∘ h.lg) ∪ Set.range (π ∘ h.rg), z^3 = 1 := by
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · have eq : h.lg (third m x) = h.lg x ^ 3 := Subtype.ext (h.L3 x)
      rw [Function.comp_apply,← map_pow,← eq]
      exact (kill x).1
    · have eq : h.rg (third m x) = h.rg x ^ 3 := Subtype.ext (h.R3 x)
      rw [Function.comp_apply,← map_pow,← eq]
      exact (kill x).2
  obtain ⟨_,p⟩ := finite_three (h.gen_image π s) fin cp
    (h.central_index π s l f fs d df ⟨k,hk⟩)
  exact IsPGroup.iff_card.mp p

/-- Lemma 2 in the note, with the exponent-three input displayed. -/
theorem lemma_two (h : IsMoufang m e) (input : Exp3Input m) : ∃ k : ℕ, h.N.index = 3^k := by
  rw [index_eq_card]
  apply h.quotient_three input (QuotientGroup.mk' h.N) (QuotientGroup.mk'_surjective h.N)
  intro x
  exact ⟨(QuotientGroup.eq_one_iff _).mpr (subset_normalClosure ⟨x,Or.inl rfl⟩),
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure ⟨x,Or.inr rfl⟩)⟩

theorem centerless (h : IsMoufang m e) (input : Exp3Input m)
    (z : ∀ t, t ∈ Nucleus m → t ∈ Commutant m → t = e) : Commutant m = {e} :=
  h.centerless_of_index (h.lemma_two input) z

theorem positive_doro (h : IsMoufang m e) (input : Exp3Input m)
    (hn : Nucleus m = {e}) : Normal m e (Commutant m) := by
  rw [h.centerless input (fun t ht _ => by rwa [hn,Set.mem_singleton_iff] at ht)]
  exact ⟨T,m,e,id,h,rfl,fun _ _ => rfl,fun _ => Iff.rfl⟩

#print axioms lemma_two
#print axioms centerless
#print axioms positive_doro
end Doro.IsMoufang
end
