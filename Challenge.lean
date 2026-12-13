module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The commutant of a Moufang loop

Theorem A refutes Doro's conjecture. Theorem B proves a positive result under
a finiteness hypothesis that holds for every finitely generated Moufang loop.
The last section states the results on exponent three used in the proof.

All carriers lie in Type. The only omitted proofs here are the theorems
listed in comparator.json. Solution imports their proofs independently.
-/

@[expose] public noncomputable section
namespace Doro
set_option autoImplicit false

/-- A loop with identity e, unique left and right division and the Moufang identity. -/
structure IsMoufang {T : Type} (m : T → T → T) (e : T) : Prop where
  unitL : ∀ x, m e x = x
  unitR : ∀ x, m x e = x
  bijL : ∀ x, Function.Bijective (m x)
  bijR : ∀ y, Function.Bijective (fun x => m x y)
  mf : ∀ x y z, m (m x y) (m z x) = m (m x (m y z)) x

variable {T : Type} {m : T → T → T} {e : T}

/-- Elements commuting with every element of the loop. -/
def Commutant (m : T → T → T) : Set T := {c | ∀ x, m c x = m x c}

/-- The left nucleus. The three nuclei coincide for Moufang loops. -/
def Nucleus (m : T → T → T) : Set T :=
  {u | ∀ x y, m (m u x) y = m u (m x y)}

/-- A normal subloop is the kernel of a homomorphism to a Moufang loop. -/
def Normal (m : T → T → T) (e : T) (S : Set T) : Prop :=
  ∃ (R : Type) (n : R → R → R) (i : R) (f : T → R),
    IsMoufang n i ∧ f e = i ∧ (∀ x y, f (m x y) = n (f x) (f y)) ∧
      (∀ z, z ∈ S ↔ f z = i)

/-- A subloop contains the identity and is closed under product and both divisions. -/
def Subloop (m : T → T → T) (e : T) (S : Set T) : Prop :=
  e ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S,
    m x y ∈ S ∧ (∃ z ∈ S, m x z = y) ∧ (∃ z ∈ S, m z x = y)

/-- Every finite set lies in some finite subloop. -/
def LocallyFinite (m : T → T → T) (e : T) : Prop :=
  ∀ s : Finset T, ∃ S : Set T, S.Finite ∧ (↑s : Set T) ⊆ S ∧ Subloop m e S

/-- Some finite set is contained in no proper subloop. -/
def FinitelyGenerated (m : T → T → T) (e : T) : Prop :=
  ∃ s : Finset T, ∀ S : Set T, Subloop m e S → (↑s : Set T) ⊆ S → ∀ x, x ∈ S

/-- Theorem A gives a countably infinite, locally finite counterexample of exponent three. -/
theorem theorem_A :
    ∃ (T : Type) (m : T → T → T) (e : T),
      Countable T ∧ Infinite T ∧ IsMoufang m e ∧ LocallyFinite m e ∧
      (∀ x, m (m x x) x = e) ∧ Nucleus m = {e} ∧ ¬ Normal m e (Commutant m) := by
  sorry

/-- Doro's conjecture says that trivial nucleus implies normality of the commutant. -/
def DoroConjecture : Prop :=
  ∀ (T : Type) (m : T → T → T) (e : T), IsMoufang m e →
    Nucleus m = {e} → Normal m e (Commutant m)

/-- The conjecture fails without further hypotheses. -/
theorem doro_false : ¬ DoroConjecture := by
  sorry

namespace IsMoufang

/-- The center consists of the nuclear elements that commute with every element. -/
def loopCenter (m : T → T → T) := Nucleus m ∩ Commutant m

/-- A quotient by the center, presented by a surjective homomorphism with that kernel. -/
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

/-- Every Moufang loop admits a quotient by its center. -/
theorem center_quotient_exists (h : IsMoufang m e) : Nonempty (CenterQuot m e) := by
  sorry

/-- Choose one such quotient to define the upper central series. -/
def cq (h : IsMoufang m e) := Classical.choice h.center_quotient_exists

/-- Start at the identity. The next term is the preimage of the previous
term for the quotient by the center. -/
def upper : (d : ℕ) → {T : Type} → {m : T → T → T} → {e : T} → IsMoufang m e → Set T
  | 0, _, _, e, _ => {e}
  | d+1, _, _, _, h => h.cq.f ⁻¹' upper d h.cq.loop

/-- The cube (xx)x. -/
def third (m : T → T → T) (x : T) := m (m x x) x

end IsMoufang
open IsMoufang

/-- A finite quotient of exponent dividing three through which every
surjection onto a Moufang loop of exponent dividing three factors. -/
def FiniteMaxQuotient (m : T → T → T) : Prop :=
  ∃ (V : Type) (p : V → V → V) (o : V) (q : T → V),
    IsMoufang p o ∧ Finite V ∧ Function.Surjective q ∧
    (∀ x y, q (m x y) = p (q x) (q y)) ∧ (∀ x, third p x = o) ∧
    ∀ (U : Type) (n : U → U → U) (i : U), IsMoufang n i →
      ∀ f : T → U, Function.Surjective f → (∀ x y, f (m x y) = n (f x) (f y)) →
      (∀ x, third n x = i) → ∃ g : V → U, f = g ∘ q

/-- One finite stage contains the entire commutant. A trivial center forces
a trivial commutant, and a trivial nucleus forces a normal commutant. -/
def Positive (h : IsMoufang m e) : Prop :=
  (∃ j : ℕ, Commutant m ⊆ h.upper j) ∧
    (loopCenter m = {e} → Commutant m = {e}) ∧
    (Nucleus m = {e} → Normal m e (Commutant m))

/-- Theorem B under the finite largest quotient hypothesis. -/
theorem theorem_B_max (h : IsMoufang m e) (mx : FiniteMaxQuotient m) : Positive h := by
  sorry

/-- Finite generation suffices for the finite largest quotient hypothesis. -/
theorem finite_max_of_fg (h : IsMoufang m e) (fg : FinitelyGenerated m e) :
    FiniteMaxQuotient m := by
  sorry

/-- Theorem B for all finitely generated Moufang loops. -/
theorem theorem_B_fg (h : IsMoufang m e) (fg : FinitelyGenerated m e) : Positive h := by
  sorry

/-- Theorem B for all finite Moufang loops. -/
theorem theorem_B_finite [Finite T] (h : IsMoufang m e) : Positive h := by
  sorry

/-! ## Exponent dividing three -/

namespace IsMoufang
open Equiv

/-- Left translation by x as a permutation. -/
def L (h : IsMoufang m e) (x : T) : Perm T := Equiv.ofBijective _ (h.bijL x)

/-- Right translation by x as a permutation. -/
def R (h : IsMoufang m e) (x : T) : Perm T := Equiv.ofBijective _ (h.bijR x)

/-- The multiplication group generated by all left and right translations. -/
def G (h : IsMoufang m e) : Subgroup (Perm T) :=
  Subgroup.closure (Set.range h.L ∪ Set.range h.R)

end IsMoufang

/-- Nagy's finiteness theorem, including the trivial loop. -/
theorem nagy_finite (h : IsMoufang m e) (fg : FinitelyGenerated m e)
    (cube : ∀ x, third m x = e) : Finite T := by
  sorry

/-- Nagy's Lemma 3 embeds the sandwich product S into a commutative Moufang loop
of triple the order. The generator count concerns a given set, without minimality. -/
theorem nagy_lemma_three (h : IsMoufang m e) (s : Finset T)
    (gen : ∀ P : Set T, Subloop m e P → (↑s : Set T) ⊆ P → ∀ x, x ∈ P)
    (cube : ∀ x, third m x = e) :
    let S := fun x y => m (m (m x x) y) (m x x)
    Finite T ∧ IsMoufang S e ∧
    ∃ (U : Type) (n : U → U → U) (i : U) (f : T → U) (F : Finset U),
      IsMoufang n i ∧ (∀ x y, n x y = n y x) ∧ (∀ x, third n x = i) ∧
      Function.Injective f ∧ f e = i ∧ (∀ x y, f (S x y) = n (f x) (f y)) ∧
      F.card = s.card + 1 ∧
      (∀ P : Set U, Subloop n i P → (↑F : Set U) ⊆ P → ∀ x, x ∈ P) ∧
      Finite U ∧ Nat.card U = 3 * Nat.card T := by
  sorry

/-- The multiplication group has finite order a power of three. -/
theorem nagy_mlt (h : IsMoufang m e) (fg : FinitelyGenerated m e)
    (cube : ∀ x, third m x = e) : ∃ k : ℕ, Nat.card h.G = 3^k := by
  sorry

/-- The loop itself has finite order a power of three. -/
theorem order_three (h : IsMoufang m e) (fg : FinitelyGenerated m e)
    (cube : ∀ x, third m x = e) : ∃ k : ℕ, Nat.card T = 3^k := by
  sorry

end Doro
end
