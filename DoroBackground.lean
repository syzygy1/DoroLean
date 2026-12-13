module

public import DoroPositive
/-! Definitions for finite generation, exponent-three images and the conclusions of
Theorem B. Nagy.lean proves NagyInput. DoroComplete.lean supplies the final theorems. -/
@[expose] public noncomputable section
namespace Doro
open IsMoufang
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {T U : Type} {m : T → T → T} {e : T} {n : U → U → U} {i : U}

def FinitelyGenerated (m : T → T → T) (e : T) : Prop :=
  ∃ s : Finset T, ∀ S : Set T, Subloop m e S → (↑s : Set T) ⊆ S → ∀ x, x ∈ S

lemma finite_fg [Finite T] (m : T → T → T) (e : T) : FinitelyGenerated m e := by
  let := Fintype.ofFinite T
  exact ⟨Finset.univ,fun _ _ incl x => incl (Finset.mem_univ x)⟩

lemma fg_image (h : IsMoufang m e) (l : IsMoufang n i) (fg : FinitelyGenerated m e)
    (f : T → U) (s : Function.Surjective f) (d : ∀ x y, f (m x y) = n (f x) (f y)) :
    FinitelyGenerated n i := by
  classical
  obtain ⟨t,ht⟩ := fg
  refine ⟨t.image f,?_⟩
  intro S hs hi y
  have fe : f e = i := by
    apply (l.bijL (f e)).1
    rw [← d,h.unitL,l.unitR]
  have pre : Subloop m e (f ⁻¹' S) := by
    refine ⟨show f e ∈ S from fe.symm ▸ hs.1,?_⟩
    intro x hx z hz
    obtain ⟨p,⟨a,ha,da⟩,⟨b,hb,db⟩⟩ := hs.2 (f x) hx (f z) hz
    obtain ⟨u,hu⟩ := (h.bijL x).2 z
    obtain ⟨v,hv⟩ := (h.bijR x).2 z
    have ua : f u = a := (l.bijL (f x)).1 ((d x u).symm.trans ((congrArg f hu).trans da.symm))
    have vb : f v = b := (l.bijR (f x)).1 ((d v x).symm.trans ((congrArg f hv).trans db.symm))
    exact ⟨show f (m x z) ∈ S by rwa [d],⟨u,show f u ∈ S by rwa [ua],hu⟩,
      ⟨v,show f v ∈ S by rwa [vb],hv⟩⟩
  obtain ⟨x,rfl⟩ := s y
  exact ht _ pre (fun z hz => hi (Finset.mem_image.mpr ⟨z,hz,rfl⟩)) x

/-- Finiteness conclusion of Nagy, Lemma 3 (2001), including the trivial loop. -/
def NagyInput : Prop :=
  ∀ (T : Type) (m : T → T → T) (e : T), IsMoufang m e →
    FinitelyGenerated m e → (∀ x, third m x = e) → Finite T

/-- The order conclusion used from Vojtěchovský, Proposition 2.1 (2006). -/
def OrderInput : Prop :=
  ∀ (T : Type) (m : T → T → T) (e : T), IsMoufang m e →
    Finite T → (∀ x, third m x = e) → ∃ k : ℕ, Nat.card T = 3^k

/-- A finite exponent-dividing-three quotient through which all
surjective maps to exponent-dividing-three loops factor. -/
def FiniteMaxQuotient (m : T → T → T) : Prop :=
  ∃ (V : Type) (p : V → V → V) (o : V) (q : T → V),
    IsMoufang p o ∧ Finite V ∧ Function.Surjective q ∧
    (∀ x y, q (m x y) = p (q x) (q y)) ∧ (∀ x, third p x = o) ∧
    ∀ (U : Type) (n : U → U → U) (i : U), IsMoufang n i →
      ∀ f : T → U, Function.Surjective f → (∀ x y, f (m x y) = n (f x) (f y)) →
      (∀ x, third n x = i) → ∃ g : V → U, f = g ∘ q

/-- The positive conclusions collected in one predicate. -/
def Positive (h : IsMoufang m e) : Prop :=
  (∃ j : ℕ, Commutant m ⊆ h.upper j) ∧
    (loopCenter m = {e} → Commutant m = {e}) ∧
    (Nucleus m = {e} → Normal m e (Commutant m))

theorem positive (h : IsMoufang m e) (input : Exp3Input m) : Positive h := by
  refine ⟨h.theorem_B input,?_,h.positive_doro input⟩
  intro z
  apply h.centerless input
  intro t a b
  have ht : t ∈ loopCenter m := ⟨a,b⟩
  rwa [z,Set.mem_singleton_iff] at ht

end Doro
end
