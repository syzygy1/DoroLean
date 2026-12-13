module

public import DoroCenter

@[expose] public noncomputable section
namespace Doro
open Subgroup Equiv
set_option autoImplicit false
set_option maxHeartbeats 800000

lemma map_conditions {G H : Type} [Group G] [Group H] (N : Subgroup G) [N.Normal]
    (idx : ∃ k : ℕ, N.index = 3^k) (f : G) (cf : ∀ n ∈ N, Commute f n)
    (φ : G →* H) (s : Function.Surjective φ) :
    (N.map φ).Normal ∧ (∃ k : ℕ, (N.map φ).index = 3^k) ∧ (N.map φ).index ≤ N.index ∧
    ∀ n ∈ N.map φ, Commute (φ f) n := by
  obtain ⟨k,hk⟩ := idx
  have dv := N.index_map_dvd s
  refine ⟨Subgroup.Normal.map inferInstance φ s,index_of_dvd (dv.trans (dvd_of_eq hk)),
    Nat.le_of_dvd (by rw [hk]; positivity) dv,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact (cf n hn).map φ

lemma strict_drop {G H : Type} [Group G] [Group H] (φ : G →* H) (s : Function.Surjective φ)
    (kill : center G ≤ φ.ker) (f : G) (fin : Finite (normalClosure ({f} : Set G)))
    (hit : ∃ z ∈ normalClosure ({f} : Set G), z ∈ center G ∧ z ≠ 1) :
    Nat.card (normalClosure ({φ f} : Set H)) < Nat.card (normalClosure ({f} : Set G)) := by
  rw [← Set.image_singleton,← map_normalClosure _ _ s]
  let U := normalClosure ({f} : Set G)
  have sur := φ.subgroupMap_surjective U
  have : Finite (U.map φ) := Finite.of_surjective _ sur
  let := Fintype.ofFinite U
  let := Fintype.ofFinite (U.map φ)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _ sur
  intro inj
  obtain ⟨z,hz,hc,ne⟩ := hit
  apply ne
  have dz : φ z = φ 1 := (MonoidHom.mem_ker.mp (kill hc)).trans (map_one φ).symm
  exact congrArg Subtype.val (inj (show φ.subgroupMap U ⟨z,hz⟩ = φ.subgroupMap U 1 from Subtype.ext dz))

namespace IsMoufang
variable {T : Type} {m : T → T → T} {e : T}

lemma upper_unit (h : IsMoufang m e) (j : ℕ) : e ∈ h.upper j := by
  induction j generalizing T with
  | zero => rfl
  | succ j ih =>
    rw [upper_succ,h.cq.unit]
    exact ih _

/-- Each central quotient reduces the size of the normal closure strictly
until the permutation is trivial. -/
theorem upper_of_bound (j : ℕ) (h : IsMoufang m e) (N : Subgroup h.G) [N.Normal]
    (idx : ∃ k : ℕ, N.index = 3^k) (f : h.G) (hf : f^3 = 1) (cf : ∀ n ∈ N, Commute f n)
    (size : Nat.card (normalClosure ({f} : Set h.G)) ≤ j) : f.val e ∈ h.upper j := by
  induction j generalizing T with
  | zero =>
    have := (closure_bound N idx f hf cf).1
    exact (Nat.not_lt_of_ge size Nat.card_pos).elim
  | succ j ih =>
    by_cases ne : f = 1
    · subst f
      exact h.upper_unit _
    obtain ⟨φ,s,d,kill⟩ := h.descend_center
    obtain ⟨nor,idx',_,cf'⟩ := map_conditions N idx f cf φ s
    obtain ⟨fin,_,hit⟩ := closure_bound N idx f hf cf
    have lt := strict_drop φ s kill f fin (hit ne)
    have hf' : (φ f)^3 = 1 := by rw [← map_pow,hf,map_one]
    rw [upper_succ,d,h.cq.unit]
    exact ih h.cq.loop (N.map φ) idx' (φ f) hf' cf' (Nat.le_of_lt_succ (lt.trans_le size))

/-- Uniform upper central depth, depending only on the index of the cube subgroup. -/
theorem upper_of_index (h : IsMoufang m e) (idx : ∃ k : ℕ, h.N.index = 3^k) :
    Commutant m ⊆ h.upper (bound h.N.index + 1) := by
  intro c hc
  obtain ⟨φ,s,d,kill⟩ := h.descend_center
  obtain ⟨nor,idx',le,cf'⟩ := map_conditions h.N idx (h.rg c) (h.centralizes_N hc) φ s
  have hf' : (φ (h.rg c))^3 = 1 := by
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (kill (h.cube_center hc))
  have sz := (closure_bound _ idx' _ hf' cf').2.1 _ le
  have eq : (h.rg c).val e = c := h.unitL c
  rw [upper_succ,← eq,d,h.cq.unit]
  exact h.cq.loop.upper_of_bound _ _ idx' _ hf' cf' sz

/-- Theorem B with a single explicit input about exponent-three images. -/
theorem theorem_B (h : IsMoufang m e) (input : Exp3Input m) :
    ∃ j : ℕ, Commutant m ⊆ h.upper j :=
  ⟨_,h.upper_of_index (h.lemma_two input)⟩

#print axioms upper_of_index
#print axioms theorem_B

end IsMoufang
end Doro
end
