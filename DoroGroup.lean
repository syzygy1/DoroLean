module

public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Tactic.Group
public import DoroCubes

@[expose] public noncomputable section
namespace Doro
open Subgroup
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A uniform bound from transfer and Schreier's rank inequality. -/
def bound (r : ℕ) := (r * 3) ^ (r * r) * r

open scoped IsMulCommutative in
theorem finite_three_bounded {P : Type} [Group P] {S : Set P}
    (gen : closure S = ⊤) (fin : S.Finite) (cube : ∀ s ∈ S, s ^ 3 = 1)
    (idx : ∃ k : ℕ, (center P).index = 3 ^ k) :
    Finite P ∧ IsPGroup 3 P ∧
      ∀ r : ℕ, (center P).index ≤ r → Nat.card S ≤ r → Nat.card P ≤ bound r := by
  obtain ⟨k,hk⟩ := idx
  have : Group.FG P := Group.fg_iff.mpr ⟨S,gen,fin⟩
  have : (center P).FiniteIndex := ⟨by rw [hk]; positivity⟩
  let t := MonoidHom.transferCenterPow P
  have ht (x : P) : t x ^ 3 = 1 := by
    have hx : x ∈ closure S := by rw [gen]; exact mem_top _
    induction hx using closure_induction with
    | mem y hy => rw [← map_pow,cube y hy,map_one]
    | one => rw [map_one,one_pow]
    | mul u v _ _ a b => rw [map_mul,mul_pow,a,b,mul_one]
    | inv u _ a => rw [map_inv,inv_pow,a,inv_one]
  have exp (x : P) : x ^ (3 ^ (k+1)) = 1 := by
    rw [pow_succ,← hk,pow_mul,← MonoidHom.transferCenterPow_apply,← Subgroup.coe_pow]
    exact congrArg Subtype.val (ht x)
  have : Group.FG (center P) := fg_of_index_ne_zero _
  have d := card_dvd_exponent_pow_rank' (center P) (n:=3^(k+1))
    (fun z => Subtype.ext (by rw [Subgroup.coe_pow,exp]; rfl))
  have fz := ne_zero_of_dvd_ne_zero (by positivity) d
  refine ⟨Nat.finite_of_card_ne_zero (by rw [← (center P).card_mul_index,hk]; exact mul_ne_zero fz (by positivity)), fun x => ⟨k+1,exp x⟩,?_⟩
  intro r hi hs
  have hr : Group.rank P ≤ r := by
    let := fin.fintype
    rw [Nat.card_eq_fintype_card,← fin.card_toFinset] at hs
    exact (Group.rank_le (S:=fin.toFinset) (by rwa [fin.coe_toFinset])).trans hs
  have hr' := (center P).rank_le_index_mul_rank.trans (Nat.mul_le_mul hi hr)
  have hc := Nat.le_of_dvd (by positivity) d
  rw [pow_succ,← hk] at hc
  rw [← (center P).card_mul_index]
  have pos : 0 < (center P).index := by rw [hk]; positivity
  exact Nat.mul_le_mul (hc.trans ((Nat.pow_le_pow_right (by positivity) hr').trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right 3 hi) _))) hi

/-- Transfer gives a direct proof of the group-theoretic finiteness step in §4. -/
theorem finite_three {P : Type} [Group P] {S : Set P}
    (gen : closure S = ⊤) (fin : S.Finite) (cube : ∀ s ∈ S, s ^ 3 = 1)
    (idx : ∃ k : ℕ, (center P).index = 3 ^ k) : Finite P ∧ IsPGroup 3 P := by
  obtain ⟨a,b,_⟩ := finite_three_bounded gen fin cube idx
  exact ⟨a,b⟩

lemma index_of_dvd {n k : ℕ} (h : n ∣ 3^k) : ∃ i : ℕ, n = 3^i := by
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp h
  exact ⟨i,e⟩

/-- A single bound independent of the chosen element, and a central fixed point
whenever the normal closure is nontrivial. -/
theorem closure_bound {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (idx : ∃ k : ℕ, N.index = 3^k) (f : G) (hf : f^3 = 1) (cf : ∀ n ∈ N, Commute f n) :
    let U := normalClosure ({f} : Set G)
    Finite U ∧ (∀ r : ℕ, N.index ≤ r → Nat.card U ≤ bound r) ∧
    (f ≠ 1 → ∃ z ∈ U, z ∈ center G ∧ z ≠ 1) := by
  obtain ⟨k,hk⟩ := idx
  let S := Group.conjugatesOfSet ({f} : Set G)
  let U := normalClosure ({f} : Set G)
  have hU (n : G) (hn : n ∈ N) : ∀ u ∈ U, Commute n u := by
    apply IsMoufang.comm_closure
    intro v hv
    obtain ⟨t,ht,htv⟩ := Group.mem_conjugatesOfSet_iff.mp hv
    obtain ⟨g,rfl⟩ := isConj_iff.mp htv
    obtain rfl : t = f := ht
    have d := (cf (g⁻¹*n*(g⁻¹)⁻¹) (Subgroup.Normal.conj_mem _ hn _)).symm
    apply IsMoufang.cancel_conj (r := g⁻¹)
    rw [show g⁻¹ * (g * t * g⁻¹) * (g⁻¹)⁻¹ = t by group]
    exact d
  have : U.Normal := inferInstanceAs (normalClosure ({f} : Set G)).Normal
  let act : G →* MulAut U := MulAut.conjNormal
  have sub : N ≤ act.ker := by
    intro n hn
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    change n * (u:G) * n⁻¹ = u
    exact mul_inv_eq_iff_eq_mul.mpr (hU n hn u u.property).eq
  have hd := index_dvd_of_le sub
  rw [index_ker,hk] at hd
  obtain ⟨j,hj⟩ := index_of_dvd hd
  have : Finite act.range := Nat.finite_of_card_ne_zero (by rw [hj]; positivity)
  have hfU : f ∈ U := subset_normalClosure (Set.mem_singleton _)
  let orbit := fun r : act.range => ((r.val ⟨f,hfU⟩ : U):G)
  have incl : S ⊆ Set.range orbit := by
    intro x hx
    obtain ⟨a,ha,ha'⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,hg⟩ := isConj_iff.mp ha'
    rw [show a = f from ha] at hg
    exact ⟨act.rangeRestrict g, hg⟩
  have fin := (Set.finite_range orbit).subset incl
  have zi : (center U).index ∣ N.index := by
    have d : N.subgroupOf U ≤ center U := by
      intro u hu
      exact mem_center_iff.mpr (fun z => Subtype.ext (hU u hu z z.property).symm.eq)
    exact (index_dvd_of_le d).trans (relIndex_dvd_index_of_normal N U)
  have hp : ∀ u ∈ U.subtype ⁻¹' S, u^3 = (1:U) := by
    intro u hu
    obtain ⟨a,ha,hau⟩ := Group.mem_conjugatesOfSet_iff.mp (show (u:G) ∈ S from hu)
    obtain ⟨g,hg⟩ := isConj_iff.mp hau
    apply Subtype.ext
    rw [Subgroup.coe_pow,← hg,conj_pow,show a = f from ha,hf,mul_one,mul_inv_cancel]
    rfl
  obtain ⟨fu,pu,bd⟩ := finite_three_bounded (P:=U) (closure_preimage_eq_top S)
    (fin.preimage U.subtype_injective.injOn) hp (index_of_dvd (zi.trans (dvd_of_eq hk)))
  refine ⟨fu,?_,?_⟩
  · intro r hr
    have pos : 0 < N.index := by rw [hk]; positivity
    apply bd r ((Nat.le_of_dvd pos zi).trans hr)
    let := fin.fintype
    let := (Set.finite_range orbit).fintype
    have le : Nat.card (U.subtype ⁻¹' S) ≤ Nat.card S := by
      apply Nat.card_le_card_of_injective (fun z => ⟨z.val.val,z.property⟩)
      intro a b eq
      exact Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) eq))
    exact le.trans ((Nat.card_le_card_of_injective _ (Set.inclusion_injective incl)).trans
      ((Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f:=orbit))).trans
      ((Nat.le_of_dvd (by positivity) hd).trans (hk ▸ hr))))
  intro hne
  have hu : Nontrivial U := ⟨⟨⟨f,hfU⟩,1,fun e => hne (congrArg Subtype.val e)⟩⟩
  obtain ⟨l,hl,e⟩ := pu.nontrivial_iff_card.mp hu
  have p := IsPGroup.of_card hj
  have d : 3 ∣ Nat.card U := by rw [e]; exact dvd_pow_self _ hl.ne'
  have one : (1:U) ∈ MulAction.fixedPoints act.range U := by
    apply MulAction.mem_fixedPoints.mpr
    intro g
    exact map_one (g.val : MulAut U)
  obtain ⟨u,hfix,ne⟩ := p.exists_fixed_point_of_prime_dvd_card_of_fixed_point U d one
  refine ⟨u,u.property,?_,fun eq => ne (Subtype.ext eq.symm)⟩
  apply mem_center_iff.mpr
  intro g
  apply mul_inv_eq_iff_eq_mul.mp
  exact congrArg Subtype.val (MulAction.mem_fixedPoints.mp hfix (act.rangeRestrict g))

/-- Fixed point argument for a centerless group. -/
theorem trivial_of_cube {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (idx : ∃ k : ℕ, N.index = 3^k) (cz : ∀ z ∈ center G, z = 1)
    (f : G) (hf : f^3 = 1) (cf : ∀ n ∈ N, Commute f n) : f = 1 := by
  by_contra hne
  obtain ⟨z,_,hc,ne⟩ := (closure_bound N idx f hf cf).2.2 hne
  exact ne (cz z hc)

#print axioms closure_bound
end Doro
end
