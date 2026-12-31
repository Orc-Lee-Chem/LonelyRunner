import R9MultiExtra
import HalfCut
import FlatExists
import UniformLabels
import UniformCore

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- HalfCut
#check GB18.Multi.spectral_budget
#check GB18.Multi.half_budget
#check GB18.Multi.spectral_core
#check GB18.Multi.half_cut_core
#print axioms GB18.Multi.spectral_budget
#print axioms GB18.Multi.half_budget
#print axioms GB18.Multi.spectral_core
#print axioms GB18.Multi.half_cut_core

-- FlatExists
#check GB18.Label.mem_hull
#check GB18.Label.hull_flat
#check GB18.Label.nonzero_zeroOn
#check GB18.Label.supported_dimension
#check GB18.Label.exchange_zero
#check GB18.Label.pins_exist
#check GB18.Label.flat_exists
#print axioms GB18.Label.mem_hull
#print axioms GB18.Label.hull_flat
#print axioms GB18.Label.nonzero_zeroOn
#print axioms GB18.Label.supported_dimension
#print axioms GB18.Label.exchange_zero
#print axioms GB18.Label.pins_exist
#print axioms GB18.Label.flat_exists

-- UniformLabels
#check GB18.Label.mem_labels
#check GB18.Label.compatible.away
#check GB18.Label.flat_away
#check GB18.Label.dimension_cut
#print axioms GB18.Label.mem_labels
#print axioms GB18.Label.compatible.away
#print axioms GB18.Label.flat_away
#print axioms GB18.Label.dimension_cut

-- UniformCore
#check GB18.Multi.units_card
#check GB18.Multi.interval_budget
#check GB18.Multi.corank_core
#check GB18.Multi.corank_half_core
#check GB18.Multi.small_q_budget
#check GB18.Multi.corank_linear_core
#print axioms GB18.Multi.units_card
#print axioms GB18.Multi.interval_budget
#print axioms GB18.Multi.corank_core
#print axioms GB18.Multi.corank_half_core
#print axioms GB18.Multi.small_q_budget
#print axioms GB18.Multi.corank_linear_core
