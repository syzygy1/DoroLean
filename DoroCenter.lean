module

public import DoroQuotient

@[expose] public noncomputable section
namespace Doro.IsMoufang
open Subgroup Equiv
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {T : Type} {m : T → T → T} {e : T}

def loopCenter (m : T → T → T) := Nucleus m ∩ Commutant m

lemma central_translation (h : IsMoufang m e) {z : T} (hz : z ∈ loopCenter m) :
    h.lg z ∈ center h.G := by
  obtain ⟨hn,hc⟩ := hz
  have right (x y : T) : m (m x y) z = m x (m y z) := by
    apply (h.bijL z).1
    rw [← hn,← h.mf,hn]
  apply mem_center_iff.mpr
  intro g
  apply Subtype.ext
  suffices d : Commute (h.L z) g.val from d.symm.eq
  refine comm_closure ?_ g.val g.property
  rintro a (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · rw [h.commLR hc]
    exact Perm.ext fun y => right x y
  · exact Perm.ext fun y => (hn y x).symm

/-- A surjective loop map with kernel precisely the center. -/
structure CenterQuot (m : T → T → T) (e : T) where
  U : Type
  n : U → U → U
  i : U
  loop : IsMoufang n i
  f : T → U
  surj : Function.Surjective f
  prod : ∀ x y, f (m x y) = n (f x) (f y)
  unit : f e = i
  ker : ∀ x, f x = i ↔ x ∈ loopCenter m

/-- Construct the ordinary center quotient using orbits of the center of Mlt. -/
theorem center_quotient_exists (h : IsMoufang m e) : Nonempty (CenterQuot m e) := by
  let p := fun x => {y : T | ∃ g ∈ center h.G, g.val x = y}
  let f := Set.rangeFactorization p
  have eq (x y : T) : f x = f y ↔ ∃ g ∈ center h.G, g.val x = y := by
    constructor
    · intro he
      have hy : y ∈ p y := ⟨1,one_mem _,rfl⟩
      rwa [← show p x = p y from congrArg Subtype.val he] at hy
    · rintro ⟨g,hg,rfl⟩
      apply Subtype.ext
      change p x = p (g.val x)
      ext z
      constructor
      · rintro ⟨r,hr,rfl⟩
        refine ⟨r * g⁻¹,mul_mem hr (inv_mem hg),?_⟩
        change r.val (g.val⁻¹ (g.val x)) = _
        rw [Perm.inv_def, Equiv.symm_apply_apply]
      · rintro ⟨r,hr,rfl⟩
        exact ⟨r*g,mul_mem hr hg,rfl⟩
  have comp (x y a b : T) (ha : f x = f a) (hb : f y = f b) : f (m x y) = f (m a b) := by
    obtain ⟨g,hg,rfl⟩ := (eq x a).mp ha
    obtain ⟨k,hk,rfl⟩ := (eq y b).mp hb
    apply (eq _ _).mpr
    refine ⟨g*k,mul_mem hg hk,?_⟩
    have d : m x (k.val y) = k.val (m x y) :=
      congrArg (fun w : h.G => w.val y) (mem_center_iff.mp hk (h.lg x))
    change g.val (k.val (m x y)) = _
    rw [← d]
    exact congrArg (fun w : h.G => w.val x) (mem_center_iff.mp hg (h.rg (k.val y))).symm
  obtain ⟨n,l,d⟩ := h.quotient_loop f Set.rangeFactorization_surjective comp
  refine ⟨⟨_,n,_,l,f,Set.rangeFactorization_surjective,d,rfl,?_⟩⟩
  intro x
  rw [eq_comm,eq]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨a,b,_⟩ := h.central_perm g hg
    exact ⟨a,b⟩
  · intro hx
    exact ⟨h.lg x,h.central_translation hx,h.unitR x⟩

def cq (h : IsMoufang m e) := Classical.choice h.center_quotient_exists

/-- The upper central series, recursively taking the inverse image under Q → Q/Z(Q). -/
def upper : (d : ℕ) → {T : Type} → {m : T → T → T} → {e : T} → IsMoufang m e → Set T
  | 0, _, _, e, _ => {e}
  | d+1, _, _, _, h => h.cq.f ⁻¹' upper d h.cq.loop

lemma upper_zero (h : IsMoufang m e) : h.upper 0 = {e} := rfl
lemma upper_succ (h : IsMoufang m e) (j : ℕ) (x : T) :
    x ∈ h.upper (j+1) ↔ h.cq.f x ∈ h.cq.loop.upper j := Iff.rfl
lemma upper_one (h : IsMoufang m e) : h.upper 1 = loopCenter m :=
  Set.ext h.cq.ker

theorem descend_center (h : IsMoufang m e) :
    ∃ φ : h.G →* h.cq.loop.G, Function.Surjective φ ∧
      (∀ g : h.G, ∀ x, h.cq.f (g.val x) = (φ g).val (h.cq.f x)) ∧ center h.G ≤ φ.ker := by
  obtain ⟨φ,d,s⟩ := h.descent h.cq.loop h.cq.f h.cq.surj h.cq.prod
  refine ⟨φ,s,d,?_⟩
  intro g hg
  obtain ⟨a,b,c⟩ := h.central_perm g hg
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  apply Perm.ext
  intro y
  obtain ⟨x,rfl⟩ := h.cq.surj y
  rw [← d,c,h.cq.prod,(h.cq.ker _).mpr ⟨a,b⟩,h.cq.loop.unitL]
  rfl

end Doro.IsMoufang
end
