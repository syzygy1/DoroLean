module

import DoroWitness
import DoroComplete

-- Print the exact definitions and theorem statements alongside axiom audits.
#print Doro.IsMoufang
#print Doro.Commutant
#print Doro.Nucleus
#print Doro.Normal
#print Doro.DoroConjecture
#print Doro.LocallyFinite
#check Doro.theorem_A
#check Doro.doro_false
#check Doro.inner_witness
#check Doro.infinite_rank
#print axioms Doro.theorem_A
#print axioms Doro.doro_false
#print axioms Doro.inner_witness
#print axioms Doro.infinite_rank

#print Doro.IsMoufang.loopCenter
#print Doro.IsMoufang.CenterQuot
#check Doro.IsMoufang.center_quotient_exists
#print axioms Doro.IsMoufang.center_quotient_exists
#print Doro.IsMoufang.N
#print Doro.IsMoufang.upper
#print equations Doro.IsMoufang.upper
#print Doro.bound
#check Doro.IsMoufang.upper_of_index
#print axioms Doro.IsMoufang.upper_of_index
#print Doro.IsMoufang.Exp3Input
#print Doro.FiniteMaxQuotient
#check Doro.finite_max_of_fg
#print axioms Doro.finite_max_of_fg
#print Doro.Subloop
#print Doro.IsMoufang.third
#print Doro.IsMoufang.G
#print Doro.FinitelyGenerated
#print Doro.NagyInput
#check Doro.nagy
#check Doro.nagy_finite
#check Doro.nagy_lemma_three
#check Doro.nagy_mlt
#check Doro.order_three
#print axioms Doro.CML.finite_mlt
#print axioms Doro.nagy
#print axioms Doro.nagy_finite
#print axioms Doro.nagy_lemma_three
#print axioms Doro.nagy_mlt
#print axioms Doro.order_three
#print Doro.OrderInput
#print axioms Doro.order_input

example : Doro.NagyInput := Doro.nagy
example {T : Type} {m : T → T → T} {e : T} (h : Doro.IsMoufang m e)
    (fg : Doro.FinitelyGenerated m e) (exp3 : ∀ x, m (m x x) x = e) :
    Finite T := Doro.nagy_finite h fg exp3

#print Doro.Positive
#check Doro.theorem_B_max
#check Doro.theorem_B_fg
#check Doro.theorem_B_finite
#print axioms Doro.theorem_B_max
#print axioms Doro.theorem_B_fg
#print axioms Doro.theorem_B_finite
#check Doro.doro_fg
#print axioms Doro.doro_fg

-- The argument through the largest quotient also checks directly.
example {T : Type} {m : T → T → T} {e : T} (h : Doro.IsMoufang m e)
    (fg : Doro.FinitelyGenerated m e) : Doro.Positive h :=
  Doro.theorem_B_max h (Doro.finite_max_of_fg h fg)
