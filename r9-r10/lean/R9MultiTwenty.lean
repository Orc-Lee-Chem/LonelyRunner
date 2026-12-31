import R9MultiSparse
import SmallFlat
import TwoPins
import TwentyTriples
import TwentyRank

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- SmallFlat
#check GB18.Label.small_flat
#print axioms GB18.Label.small_flat

-- TwoPins
#check GB18.Label.unit_coeff
#check GB18.Label.sparse_coordinate
#check GB18.Label.pins_away
#print axioms GB18.Label.unit_coeff
#print axioms GB18.Label.sparse_coordinate
#print axioms GB18.Label.pins_away

-- TwentyTriples
#check GB18.Multi.six_quadratic
#check GB18.Multi.twenty_three_cut
#check GB18.Multi.twenty_pair_cut
#print axioms GB18.Multi.six_quadratic
#print axioms GB18.Multi.twenty_three_cut
#print axioms GB18.Multi.twenty_pair_cut

-- TwentyRank
#check GB18.Multi.twenty_three_rank
#print axioms GB18.Multi.twenty_three_rank
