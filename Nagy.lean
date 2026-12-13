module

public import NagyExtension
public import DoroBackground
/-!
# Nagy's finiteness theorem for exponent-three Moufang loops

The auxiliary commutative loop has the three copies X,Y,Z of the original carrier.
Restriction of certain products of translations to X yields both kinds of
translation of the original loop. Its multiplication group is therefore
a quotient of a subgroup of the larger multiplication group.
-/
@[expose] public noncomputable section
namespace Doro
open IsMoufang Subgroup Equiv
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Three
open Cover
variable (T : Type) [Exp T]

def lifts : Subgroup ((coverLoop (T:=T)).G × (h (T:=T)).G) where
  carrier := {t | ∀ x, t.1.val (X x) = X (t.2.val x)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g k u v x
    change g.1.val (k.1.val (X x)) = X (g.2.val (k.2.val x))
    rw [v x,u]
  inv_mem' := by
    intro g u x
    change g.1.val⁻¹ (X x) = X (g.2.val⁻¹ x)
    apply g.1.val.injective
    rw [u]
    simp only [Perm.inv_def, Equiv.apply_symm_apply]

theorem mlt_dvd : Nat.card (h (T:=T)).G ∣ Nat.card (coverLoop (T:=T)).G := by
  let i := (MonoidHom.fst _ _).comp (lifts T).subtype
  let p := (MonoidHom.snd _ _).comp (lifts T).subtype
  have inj : Function.Injective i := by
    intro g k e
    change g.val.1 = k.val.1 at e
    apply Subtype.ext
    apply Prod.ext e
    apply Subtype.ext
    apply Perm.ext
    intro x
    apply X.inj
    rw [← g.property x,← k.property x,e]
  have sur : Function.Surjective p := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    have d := (h (T:=T)).gen_image (MonoidHom.id _) Function.surjective_id
    conv_lhs => rw [← d]
    apply (closure_le _).mpr
    rintro _ (⟨x,rfl⟩|⟨x,rfl⟩)
    · refine ⟨⟨(coverLoop.lg (Y 1) * coverLoop.lg (Z x),h.lg x),?_⟩,rfl⟩
      intro t
      change X (1*(x*t)) = X (x*t)
      rw [le]
    · refine ⟨⟨(coverLoop.lg (Z 1) * coverLoop.lg (Y x),h.rg x),?_⟩,rfl⟩
      intro t
      change X (t*x*1) = X (t*x)
      rw [re]
  exact (card_dvd_of_surjective sur).trans (card_dvd_of_injective i inj)

theorem finite_mlt (fg : FinitelyGenerated (· * ·) (1:T)) :
    ∃ k : ℕ, Nat.card (h (T:=T)).G = 3^k := by
  obtain ⟨s,g⟩ := fg
  obtain ⟨k,hk⟩ := CML.finite_mlt _ (cover_fg s g)
  exact index_of_dvd ((mlt_dvd T).trans (dvd_of_eq hk))

end Three
variable {T : Type} {m : T → T → T} {e : T}

/-- A stronger version of the finiteness conclusion of Nagy's Lemma 3. -/
theorem nagy_mlt (h : IsMoufang m e) (fg : FinitelyGenerated m e)
    (cube : ∀ x, third m x=e) : ∃ k : ℕ, Nat.card h.G = 3^k := by
  let : Three.Exp T := {
    mul := m
    one := e
    inv := fun x => m x x
    loop := h
    sq := fun _ => rfl
    cancel := cube }
  exact Three.finite_mlt T fg

/-- Nagy's finiteness theorem, with the trivial loop included. -/
theorem nagy_finite (h : IsMoufang m e) (fg : FinitelyGenerated m e)
    (cube : ∀ x, third m x=e) : Finite T := by
  obtain ⟨k,hk⟩ := nagy_mlt h fg cube
  have : Finite h.G := Nat.finite_of_card_ne_zero (by rw [hk]; positivity)
  apply Finite.of_injective h.lg
  intro x y he
  have d : m x e = m y e := congrArg (fun g : h.G => g.val e) he
  rwa [h.unitR,h.unitR] at d

/-- This discharges the original hypothesis verbatim. -/
theorem nagy : NagyInput := fun _ _ _ => nagy_finite


/-- The embedding and size assertions of Lemma 3. The displayed S on the source
is the sandwich product (x⁻¹ y) x⁻¹. The original loop operation need not commute. -/
theorem nagy_lemma_three (h : IsMoufang m e) (s : Finset T)
    (gen : ∀ P : Set T, Subloop m e P → (↑s : Set T) ⊆ P → ∀ x, x ∈ P)
    (cube : ∀ x, third m x=e) :
    let S := fun x y => m (m (m x x) y) (m x x)
    Finite T ∧ IsMoufang S e ∧
    ∃ (U : Type) (n : U → U → U) (i : U) (f : T → U) (F : Finset U),
      IsMoufang n i ∧ (∀ x y, n x y = n y x) ∧ (∀ x, third n x = i) ∧
      Function.Injective f ∧ f e = i ∧ (∀ x y, f (S x y)=n (f x) (f y)) ∧
      F.card = s.card+1 ∧
      (∀ P : Set U, Subloop n i P → (↑F : Set U) ⊆ P → ∀ x, x ∈ P) ∧
      Finite U ∧ Nat.card U = 3 * Nat.card T := by
  let : Three.Exp T := {
    mul := m
    one := e
    inv := fun x => m x x
    loop := h
    sq := fun _ => rfl
    cancel := cube }
  have : Finite T := nagy_finite h ⟨s,gen⟩ cube
  obtain ⟨F,sz,g⟩ := Three.cover_gen s gen
  have card := Three.cover_card (T:=T)
  have : Nonempty T := ⟨e⟩
  have fin : Finite (Three.Cover T) := Nat.finite_of_card_ne_zero
    (by rw [card]; exact mul_ne_zero (by decide) Nat.card_pos.ne')
  refine ⟨inferInstance,Three.sandwichLoop,Three.Cover T,Three.prod,Three.Cover.X e,
    Three.Cover.X,F,Three.coverLoop,Three.comm,?_,fun _ _ => Three.Cover.X.inj,rfl,
    fun _ _ => rfl,sz,?_,fin,card⟩
  · intro x
    rw [third,Three.square,Three.cancel]; rfl
  · intro P sub inc
    exact g (fun x => x ∈ P) sub.1 (fun x y hx hy => (sub.2 x hx y hy).1) (fun _ hx => inc hx)

#print axioms nagy_mlt
#print axioms nagy_finite
#print axioms nagy
#print axioms nagy_lemma_three
end Doro
end
