import EntryForest
import EntryField
import WideAudit
import AngleRanges
import AngleCrowd
import RectWeight
import LiftPair

/- Aggregate audit: types and transitive axiom footprints. -/
#check GB18.AngleGram.arc_grid
#print axioms GB18.AngleGram.arc_grid
#check GB18.AngleGram.arc_cos
#print axioms GB18.AngleGram.arc_cos
#check GB18.AngleGram.real_signed
#print axioms GB18.AngleGram.real_signed
#check GB18.AngleGram.base_cos
#print axioms GB18.AngleGram.base_cos
#check GB18.AngleGram.carrier
#print axioms GB18.AngleGram.carrier
#check GB18.AngleGram.norm_incidence
#print axioms GB18.AngleGram.norm_incidence
#check GB18.AngleGram.weighted_bound
#print axioms GB18.AngleGram.weighted_bound
#check GB18.AngleGram.count_budget
#print axioms GB18.AngleGram.count_budget
#check GB18.AngleGram.mix_escape
#print axioms GB18.AngleGram.mix_escape
#check GB18.AngleGram.multi_gate
#print axioms GB18.AngleGram.multi_gate
#check GB18.AngleGram.clean
#print axioms GB18.AngleGram.clean
#check GB18.AngleGram.excess
#print axioms GB18.AngleGram.excess
#check GB18.AngleGram.nonnegative
#print axioms GB18.AngleGram.nonnegative
#check GB18.AngleGram.excess_sum
#print axioms GB18.AngleGram.excess_sum
#check GB18.AngleGram.excess_mode
#print axioms GB18.AngleGram.excess_mode
#check GB18.AngleGram.excess_cross
#print axioms GB18.AngleGram.excess_cross
#check GB18.AngleGram.excess_diagonal
#print axioms GB18.AngleGram.excess_diagonal
#check GB18.AngleGram.test
#print axioms GB18.AngleGram.test
#check GB18.AngleGram.angle_escape
#print axioms GB18.AngleGram.angle_escape
#check GB18.AngleGram.signed_gate
#print axioms GB18.AngleGram.signed_gate
#check GB18.AngleGram.norm_block
#print axioms GB18.AngleGram.norm_block
#check GB18.AngleGram.orthogonal_bound
#print axioms GB18.AngleGram.orthogonal_bound
#check GB18.AngleGram.low_cos
#print axioms GB18.AngleGram.low_cos
#check GB18.AngleGram.low_carrier
#print axioms GB18.AngleGram.low_carrier
#check GB18.AngleGram.collisions
#print axioms GB18.AngleGram.collisions
#check GB18.AngleGram.incidence
#print axioms GB18.AngleGram.incidence
#check GB18.AngleGram.loadCount
#print axioms GB18.AngleGram.loadCount
#check GB18.AngleGram.probes
#print axioms GB18.AngleGram.probes
#check GB18.AngleGram.individual_cap
#print axioms GB18.AngleGram.individual_cap
#check GB18.AngleGram.mixed_upper
#print axioms GB18.AngleGram.mixed_upper
#check GB18.AngleGram.mixed_lower
#print axioms GB18.AngleGram.mixed_lower
#check GB18.AngleGram.character
#print axioms GB18.AngleGram.character
#check GB18.AngleGram.character_sub
#print axioms GB18.AngleGram.character_sub
#check GB18.AngleGram.character_unit
#print axioms GB18.AngleGram.character_unit
#check GB18.AngleGram.char_zero
#print axioms GB18.AngleGram.char_zero
#check GB18.AngleGram.quiet_constant
#print axioms GB18.AngleGram.quiet_constant
#check GB18.AngleGram.quiet_char
#print axioms GB18.AngleGram.quiet_char
#check GB18.AngleGram.mean_char
#print axioms GB18.AngleGram.mean_char
#check GB18.AngleGram.range_check
#print axioms GB18.AngleGram.range_check
#check GB18.AngleGram.full_range
#print axioms GB18.AngleGram.full_range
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
#check GB18.Harmonic.scoreBudget
#print axioms GB18.Harmonic.scoreBudget
#check GB18.Harmonic.threshold
#print axioms GB18.Harmonic.threshold
#check GB18.Harmonic.weighted_escape
#print axioms GB18.Harmonic.weighted_escape
#check GB18.Harmonic.near_threshold
#print axioms GB18.Harmonic.near_threshold
#check GB18.Harmonic.further_threshold
#print axioms GB18.Harmonic.further_threshold
#check GB18.Harmonic.scored_lift
#print axioms GB18.Harmonic.scored_lift
#check GB18.Harmonic.sorted_escape
#print axioms GB18.Harmonic.sorted_escape
#check GB18.Harmonic.odd_residual
#print axioms GB18.Harmonic.odd_residual
#check GB18.Harmonic.sorted_odd
#print axioms GB18.Harmonic.sorted_odd
#check GB18.Harmonic.small_minor
#print axioms GB18.Harmonic.small_minor
#check GB18.Harmonic.small_ratio
#print axioms GB18.Harmonic.small_ratio
#check GB18.Harmonic.axes_independent
#print axioms GB18.Harmonic.axes_independent
#check GB18.Harmonic.aligned_sum
#print axioms GB18.Harmonic.aligned_sum
#check GB18.Harmonic.score_sum
#print axioms GB18.Harmonic.score_sum
#check GB18.Harmonic.projected_pair
#print axioms GB18.Harmonic.projected_pair
#check GB18.Harmonic.hit
#print axioms GB18.Harmonic.hit
#check GB18.Harmonic.centered
#print axioms GB18.Harmonic.centered
#check GB18.Harmonic.ordered_moment
#print axioms GB18.Harmonic.ordered_moment
#check GB18.Harmonic.recognizes
#print axioms GB18.Harmonic.recognizes
#check GB18.Harmonic.blocked_score
#print axioms GB18.Harmonic.blocked_score
#check GB18.Harmonic.harmonic_mesh
#print axioms GB18.Harmonic.harmonic_mesh
#check GB18.Harmonic.pair_floor
#print axioms GB18.Harmonic.pair_floor
#check GB18.Harmonic.low_limit
#print axioms GB18.Harmonic.low_limit
#check GB18.Harmonic.sharp_cos
#print axioms GB18.Harmonic.sharp_cos
#check GB18.Harmonic.sharp_on_arc
#print axioms GB18.Harmonic.sharp_on_arc
#check GB18.Harmonic.score_cap
#print axioms GB18.Harmonic.score_cap
#check GB18.Harmonic.independent
#print axioms GB18.Harmonic.independent
#check GB18.Harmonic.aligned
#print axioms GB18.Harmonic.aligned
#check GB18.Harmonic.score
#print axioms GB18.Harmonic.score
#check GB18.Harmonic.independent.outside
#print axioms GB18.Harmonic.independent.outside
#check GB18.Harmonic.aligned_unique
#print axioms GB18.Harmonic.aligned_unique
#check GB18.Harmonic.minors
#print axioms GB18.Harmonic.minors
#check GB18.Harmonic.score_positive
#print axioms GB18.Harmonic.score_positive
#check GB18.Harmonic.low_values
#print axioms GB18.Harmonic.low_values
#check GB18.Harmonic.low_cos
#print axioms GB18.Harmonic.low_cos
#check GB18.Harmonic.low_on_arc
#print axioms GB18.Harmonic.low_on_arc
#check GB18.Harmonic.projectionCount
#print axioms GB18.Harmonic.projectionCount
#check GB18.Harmonic.projection_count_le
#print axioms GB18.Harmonic.projection_count_le
#check GB18.Harmonic.scored_escape
#print axioms GB18.Harmonic.scored_escape
#check GB18.Harmonic.projected_escape
#print axioms GB18.Harmonic.projected_escape
#check GB18.Harmonic.quiet
#print axioms GB18.Harmonic.quiet
#check GB18.Harmonic.low
#print axioms GB18.Harmonic.low
#check GB18.Harmonic.low_mean
#print axioms GB18.Harmonic.low_mean
#check GB18.Harmonic.quiet_mode
#print axioms GB18.Harmonic.quiet_mode
#check GB18.Harmonic.quiet_product
#print axioms GB18.Harmonic.quiet_product
#check GB18.Harmonic.quiet_cap
#print axioms GB18.Harmonic.quiet_cap
#check GB18.Harmonic.triples
#print axioms GB18.Harmonic.triples
#check GB18.Harmonic.triples_full
#print axioms GB18.Harmonic.triples_full
#check GB18.Harmonic.triples_cycle
#print axioms GB18.Harmonic.triples_cycle
#check GB18.Harmonic.pairs_const
#print axioms GB18.Harmonic.pairs_const
#check GB18.Harmonic.triples_const
#print axioms GB18.Harmonic.triples_const
#check GB18.Harmonic.triples_score
#print axioms GB18.Harmonic.triples_score
#check GB18.Harmonic.triples_budget
#print axioms GB18.Harmonic.triples_budget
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
#check GB18.Forest.pinSet.prime_bound
#print axioms GB18.Forest.pinSet.prime_bound
#check GB18.Forest.local_core
#print axioms GB18.Forest.local_core
#check GB18.Forest.sparse_core
#print axioms GB18.Forest.sparse_core
#check GB18.Wide.gain
#print axioms GB18.Wide.gain
#check GB18.Wide.gain_positive
#print axioms GB18.Wide.gain_positive
#check GB18.Wide.weighted_gap
#print axioms GB18.Wide.weighted_gap
#check GB18.Wide.bandwidth
#print axioms GB18.Wide.bandwidth
#check GB18.Wide.wide_factor
#print axioms GB18.Wide.wide_factor
#check GB18.Wide.wide_lower
#print axioms GB18.Wide.wide_lower
#check GB18.Wide.wide_arc
#print axioms GB18.Wide.wide_arc
#check GB18.Wide.wide_cap
#print axioms GB18.Wide.wide_cap
#check GB18.Wide.cleared
#print axioms GB18.Wide.cleared
#check GB18.Wide.blocked
#print axioms GB18.Wide.blocked
#check GB18.Wide.triple_limit
#print axioms GB18.Wide.triple_limit
#check GB18.Wide.triple_total
#print axioms GB18.Wide.triple_total
#check GB18.Wide.wide_escape
#print axioms GB18.Wide.wide_escape
#check GB18.Wide.wide_lift
#print axioms GB18.Wide.wide_lift
#check GB18.Wide.exceptions
#print axioms GB18.Wide.exceptions
#check GB18.Wide.shortCount
#print axioms GB18.Wide.shortCount
#check GB18.Wide.blocked_le_exceptions
#print axioms GB18.Wide.blocked_le_exceptions
#check GB18.Wide.count_eq
#print axioms GB18.Wide.count_eq
#check GB18.Wide.local_lift
#print axioms GB18.Wide.local_lift
#check GB18.Wide.projected_rows
#print axioms GB18.Wide.projected_rows
#check GB18.Wide.projected_lift
#print axioms GB18.Wide.projected_lift
#check GB18.Wide.localRow
#print axioms GB18.Wide.localRow
#check GB18.Wide.localRankOne
#print axioms GB18.Wide.localRankOne
#check GB18.Wide.local_minor
#print axioms GB18.Wide.local_minor
#check GB18.Wide.local_quiet
#print axioms GB18.Wide.local_quiet
#check GB18.Wide.square_differences
#print axioms GB18.Wide.square_differences
#check GB18.Wide.wide_mass
#print axioms GB18.Wide.wide_mass
#check GB18.Wide.wide_cos
#print axioms GB18.Wide.wide_cos
#check GB18.Wide.wide_mass_lower
#print axioms GB18.Wide.wide_mass_lower
#check GB18.Axial.independent_pin
#print axioms GB18.Axial.independent_pin
#check GB18.Axial.add_zero_trace
#print axioms GB18.Axial.add_zero_trace
#check GB18.Axial.pair_twenty_two
#print axioms GB18.Axial.pair_twenty_two
#check GB18.Axial.axial_reduction
#print axioms GB18.Axial.axial_reduction
#check GB18.Axial.residual_twentyfive
#print axioms GB18.Axial.residual_twentyfive
#check GB18.Axial.active_twentyfive
#print axioms GB18.Axial.active_twentyfive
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
#check GB18.Cones.volume
#print axioms GB18.Cones.volume
#check GB18.Cones.weight
#print axioms GB18.Cones.weight
#check GB18.Cones.loss
#print axioms GB18.Cones.loss
#check GB18.Cones.weight_nonneg
#print axioms GB18.Cones.weight_nonneg
#check GB18.Cones.weight_sum
#print axioms GB18.Cones.weight_sum
#check GB18.Cones.loss_sum
#print axioms GB18.Cones.loss_sum
#check GB18.Cones.external_sum
#print axioms GB18.Cones.external_sum
#check GB18.Incidence.gain
#print axioms GB18.Incidence.gain
#check GB18.Incidence.gain_positive
#print axioms GB18.Incidence.gain_positive
#check GB18.Incidence.scalar_escape
#print axioms GB18.Incidence.scalar_escape
#check GB18.Incidence.full_grid
#print axioms GB18.Incidence.full_grid
#check GB18.Incidence.single_limit
#print axioms GB18.Incidence.single_limit
#check GB18.Incidence.pair_min
#print axioms GB18.Incidence.pair_min
#check GB18.Incidence.one_pair_limit
#print axioms GB18.Incidence.one_pair_limit
#check GB18.Incidence.triple_max
#print axioms GB18.Incidence.triple_max
#check GB18.Incidence.miss
#print axioms GB18.Incidence.miss
#check GB18.Incidence.miss_nonneg
#print axioms GB18.Incidence.miss_nonneg
#check GB18.Incidence.anyPair
#print axioms GB18.Incidence.anyPair
#check GB18.Incidence.pairCount
#print axioms GB18.Incidence.pairCount
#check GB18.Incidence.tripleCount
#print axioms GB18.Incidence.tripleCount
#check GB18.Incidence.cliqueCount
#print axioms GB18.Incidence.cliqueCount
#check GB18.Incidence.meetsBudget
#print axioms GB18.Incidence.meetsBudget
#check GB18.Incidence.pair_nonneg
#print axioms GB18.Incidence.pair_nonneg
#check GB18.Incidence.budget_prime
#print axioms GB18.Incidence.budget_prime
#check GB18.Incidence.no_pairs_budget
#print axioms GB18.Incidence.no_pairs_budget
#check GB18.Incidence.sparse_lift
#print axioms GB18.Incidence.sparse_lift
#check GB18.Incidence.sparse_triples
#print axioms GB18.Incidence.sparse_triples
#check GB18.Incidence.pair_total
#print axioms GB18.Incidence.pair_total
#check GB18.Incidence.triple_total
#print axioms GB18.Incidence.triple_total
#check GB18.Incidence.sparse_escape
#print axioms GB18.Incidence.sparse_escape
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
