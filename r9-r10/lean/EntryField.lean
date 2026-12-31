import TraceAudit

/- Aggregate audit: types and transitive axiom footprints. -/
#check GB18.ForestBands.numer
#print axioms GB18.ForestBands.numer
#check GB18.ForestBands.mesh
#print axioms GB18.ForestBands.mesh
#check GB18.ForestBands.edge_lower
#print axioms GB18.ForestBands.edge_lower
#check GB18.ForestBands.wedge_upper
#print axioms GB18.ForestBands.wedge_upper
#check GB18.ForestBands.budget
#print axioms GB18.ForestBands.budget
#check GB18.ForestBands.excess_bound
#print axioms GB18.ForestBands.excess_bound
#check GB18.ForestBands.local_core
#print axioms GB18.ForestBands.local_core
#check GB18.ForestBands.pair_le
#print axioms GB18.ForestBands.pair_le
#check GB18.ForestBands.mixed_le
#print axioms GB18.ForestBands.mixed_le
#check GB18.ForestBands.top_corank_mixed
#print axioms GB18.ForestBands.top_corank_mixed
#check GB18.ForestBands.top_corank
#print axioms GB18.ForestBands.top_corank
#check GB18.ForestBands.pairCone
#print axioms GB18.ForestBands.pairCone
#check GB18.ForestBands.edge_sum
#print axioms GB18.ForestBands.edge_sum
#check GB18.ForestBands.wedge_sum
#print axioms GB18.ForestBands.wedge_sum
#check GB18.ForestBands.pairSpace
#print axioms GB18.ForestBands.pairSpace
#check GB18.ForestBands.mixedSpace
#print axioms GB18.ForestBands.mixedSpace
#check GB18.ForestBands.mixed_prime
#print axioms GB18.ForestBands.mixed_prime
#check GB18.ForestBands.mixed_eligible
#print axioms GB18.ForestBands.mixed_eligible
#check GB18.ForestBands.near_mixed_budget
#print axioms GB18.ForestBands.near_mixed_budget
#check GB18.ForestBands.near_mixed
#print axioms GB18.ForestBands.near_mixed
#check GB18.ForestBands.all_mixed
#print axioms GB18.ForestBands.all_mixed
#check GB18.ForestBands.modular_budget
#print axioms GB18.ForestBands.modular_budget
#check GB18.ForestBands.sorted_budget
#print axioms GB18.ForestBands.sorted_budget
#check GB18.ForestBands.polynomial_3
#print axioms GB18.ForestBands.polynomial_3
#check GB18.ForestBands.tail_3
#print axioms GB18.ForestBands.tail_3
#check GB18.ForestBands.tripleScale
#print axioms GB18.ForestBands.tripleScale
#check GB18.ForestBands.initial
#print axioms GB18.ForestBands.initial
#check GB18.ForestBands.first_corank
#print axioms GB18.ForestBands.first_corank
#check GB18.Forest.budget
#print axioms GB18.Forest.budget
#check GB18.Forest.charge_total
#print axioms GB18.Forest.charge_total
#check GB18.Forest.excess_bound
#print axioms GB18.Forest.excess_bound
#check GB18.Forest.edges
#print axioms GB18.Forest.edges
#check GB18.Forest.wedges
#print axioms GB18.Forest.wedges
#check GB18.Forest.first_charge
#print axioms GB18.Forest.first_charge
#check GB18.Forest.first_bound
#print axioms GB18.Forest.first_bound
#check GB18.Forest.next_charge
#print axioms GB18.Forest.next_charge
#check GB18.Forest.charge
#print axioms GB18.Forest.charge
#check GB18.Forest.pinSet.prime_bound
#print axioms GB18.Forest.pinSet.prime_bound
#check GB18.Forest.local_core
#print axioms GB18.Forest.local_core
#check GB18.Forest.sparse_core
#print axioms GB18.Forest.sparse_core
#check GB18.Forest.edge_sum
#print axioms GB18.Forest.edge_sum
#check GB18.Forest.wedge_sum
#print axioms GB18.Forest.wedge_sum
#check GB18.Forest.rank_polynomial
#print axioms GB18.Forest.rank_polynomial
#check GB18.Forest.linear_budget
#print axioms GB18.Forest.linear_budget
#check GB18.Forest.sparse_linear
#print axioms GB18.Forest.sparse_linear
#check GB18.Forest.pinSet.neighbours
#print axioms GB18.Forest.pinSet.neighbours
#check GB18.Forest.cone.edge
#print axioms GB18.Forest.cone.edge
#check GB18.Forest.pinSet
#print axioms GB18.Forest.pinSet
#check GB18.Forest.select_pins
#print axioms GB18.Forest.select_pins
#check GB18.Forest.lift_three
#print axioms GB18.Forest.lift_three
#check GB18.Forest.cone
#print axioms GB18.Forest.cone
#check GB18.Forest.pinSet.cone_of_erase
#print axioms GB18.Forest.pinSet.cone_of_erase
#check GB18.ForestField.expand
#print axioms GB18.ForestField.expand
#check GB18.ForestField.axis_mem
#print axioms GB18.ForestField.axis_mem
#check GB18.ForestField.expand_le
#print axioms GB18.ForestField.expand_le
#check GB18.ForestField.expand_card
#print axioms GB18.ForestField.expand_card
#check GB18.ForestField.coordinate_pins
#print axioms GB18.ForestField.coordinate_pins
#check GB18.ForestField.small_budget
#print axioms GB18.ForestField.small_budget
#check GB18.ForestField.nearby
#print axioms GB18.ForestField.nearby
#check GB18.ForestField.coeff_zero
#print axioms GB18.ForestField.coeff_zero
#check GB18.ForestField.three_row
#print axioms GB18.ForestField.three_row
#check GB18.ForestField.eligible
#print axioms GB18.ForestField.eligible
#check GB18.ForestField.prime_lower
#print axioms GB18.ForestField.prime_lower
#check GB18.ForestField.all_cones
#print axioms GB18.ForestField.all_cones
#check GB18.ForestField.modular_budget
#print axioms GB18.ForestField.modular_budget
#check GB18.ForestField.card_units_image
#print axioms GB18.ForestField.card_units_image
#check GB18.ForestField.sorted
#print axioms GB18.ForestField.sorted
#check GB18.ForestField.numbering
#print axioms GB18.ForestField.numbering
#check GB18.ForestField.sorted_budget
#print axioms GB18.ForestField.sorted_budget
#check GB18.ForestField.sorted_linear
#print axioms GB18.ForestField.sorted_linear
#check GB18.ForestField.shortSpace
#print axioms GB18.ForestField.shortSpace
#check GB18.ForestField.axis
#print axioms GB18.ForestField.axis
#check GB18.ForestField.row_mem
#print axioms GB18.ForestField.row_mem
#check GB18.ForestFlat.parallel
#print axioms GB18.ForestFlat.parallel
#check GB18.ForestFlat.odd_parallel
#print axioms GB18.ForestFlat.odd_parallel
#check GB18.ForestFlat.sorted_odd_active
#print axioms GB18.ForestFlat.sorted_odd_active
#check GB18.ForestFlat.sorted_even_active
#print axioms GB18.ForestFlat.sorted_even_active
#check GB18.ForestFlat.active
#print axioms GB18.ForestFlat.active
#check GB18.ForestFlat.column_zero
#print axioms GB18.ForestFlat.column_zero
#check GB18.ForestFlat.no_isolated
#print axioms GB18.ForestFlat.no_isolated
#check GB18.ForestFlat.even_isolated
#print axioms GB18.ForestFlat.even_isolated
#check GB18.ForestFlat.isolated
#print axioms GB18.ForestFlat.isolated
#check GB18.ForestFlat.odd_isolated
#print axioms GB18.ForestFlat.odd_isolated
#check GB18.ForestFlat.pad_three
#print axioms GB18.ForestFlat.pad_three
#check GB18.ForestFlat.disjoint_blocks
#print axioms GB18.ForestFlat.disjoint_blocks
#check GB18.ForestFlat.trace
#print axioms GB18.ForestFlat.trace
#check GB18.ForestFlat.trace_away
#print axioms GB18.ForestFlat.trace_away
#check GB18.ForestFlat.trace_proper
#print axioms GB18.ForestFlat.trace_proper
#check GB18.ForestFlat.residual
#print axioms GB18.ForestFlat.residual
#check GB18.ForestFlat.near_rows
#print axioms GB18.ForestFlat.near_rows
#check GB18.ForestFlat.odd_reduction
#print axioms GB18.ForestFlat.odd_reduction
#check GB18.ForestFlat.even_reduction
#print axioms GB18.ForestFlat.even_reduction
#check GB18.ForestFlat.rank_prime
#print axioms GB18.ForestFlat.rank_prime
#check GB18.ForestFlat.sorted_prime
#print axioms GB18.ForestFlat.sorted_prime
#check GB18.ForestFlat.flagged_axis
#print axioms GB18.ForestFlat.flagged_axis
#check GB18.ForestFlat.nearby_admissible
#print axioms GB18.ForestFlat.nearby_admissible
#check GB18.ForestFlat.rank_split
#print axioms GB18.ForestFlat.rank_split
