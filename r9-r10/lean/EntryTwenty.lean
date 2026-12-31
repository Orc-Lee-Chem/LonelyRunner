import OrderedCut
import TripleBoundary
import SlopeAudit
import ShiftAudit

/- Aggregate audit: types and transitive axiom footprints. -/
#check GB18.Anchor.fraction
#print axioms GB18.Anchor.fraction
#check GB18.Anchor.small_fraction
#print axioms GB18.Anchor.small_fraction
#check GB18.Anchor.compare_fraction
#print axioms GB18.Anchor.compare_fraction
#check GB18.Anchor.shortSlopes
#print axioms GB18.Anchor.shortSlopes
#check GB18.Anchor.choose_anchor
#print axioms GB18.Anchor.choose_anchor
#check GB18.Anchor.anchor_slopes
#print axioms GB18.Anchor.anchor_slopes
#check GB18.Anchor.outgoing
#print axioms GB18.Anchor.outgoing
#check GB18.Anchor.directed_point
#print axioms GB18.Anchor.directed_point
#check GB18.Anchor.singleton_surplus
#print axioms GB18.Anchor.singleton_surplus
#check GB18.Anchor.directed_sum
#print axioms GB18.Anchor.directed_sum
#check GB18.Anchor.ThreeArc
#print axioms GB18.Anchor.ThreeArc
#check GB18.Anchor.isolated_vertex
#print axioms GB18.Anchor.isolated_vertex
#check GB18.Assembly.single_cut
#print axioms GB18.Assembly.single_cut
#check GB18.Assembly.any_cut
#print axioms GB18.Assembly.any_cut
#check GB18.Assembly.nontrivial_partition
#print axioms GB18.Assembly.nontrivial_partition
#check GB18.Assembly.unrestricted_triple
#print axioms GB18.Assembly.unrestricted_triple
#check GB18.Assembly.all_three
#print axioms GB18.Assembly.all_three
#check GB18.Assembly.exchange
#print axioms GB18.Assembly.exchange
#check GB18.Assembly.double_cut
#print axioms GB18.Assembly.double_cut
#check GB18.DoubleStar.other_side
#print axioms GB18.DoubleStar.other_side
#check GB18.DoubleStar.nondiv_left
#print axioms GB18.DoubleStar.nondiv_left
#check GB18.DoubleStar.budget_twenty
#print axioms GB18.DoubleStar.budget_twenty
#check GB18.DoubleStar.star_bound
#print axioms GB18.DoubleStar.star_bound
#check GB18.DoubleStar.four_floor
#print axioms GB18.DoubleStar.four_floor
#check GB18.DoubleStar.triple_constraints
#print axioms GB18.DoubleStar.triple_constraints
#check GB18.DoubleStar.ThreeArcTest
#print axioms GB18.DoubleStar.ThreeArcTest
#check GB18.DoubleStar.charge_lower
#print axioms GB18.DoubleStar.charge_lower
#check GB18.DoubleStar.two_sided_at_phase
#print axioms GB18.DoubleStar.two_sided_at_phase
#check GB18.DoubleStar.twenty_two_sides
#print axioms GB18.DoubleStar.twenty_two_sides
#check GB18.DoubleStar.mixed_short
#print axioms GB18.DoubleStar.mixed_short
#check GB18.DoubleStar.restrictHits
#print axioms GB18.DoubleStar.restrictHits
#check GB18.DoubleStar.restrictHits_total
#print axioms GB18.DoubleStar.restrictHits_total
#check GB18.DoubleStar.erase_hits
#print axioms GB18.DoubleStar.erase_hits
#check GB18.DoubleStar.leaf_hit
#print axioms GB18.DoubleStar.leaf_hit
#check GB18.DoubleStar.tree
#print axioms GB18.DoubleStar.tree
#check GB18.DoubleStar.surplus
#print axioms GB18.DoubleStar.surplus
#check GB18.DoubleStar.tree_identity
#print axioms GB18.DoubleStar.tree_identity
#check GB18.DoubleStar.stars_point
#print axioms GB18.DoubleStar.stars_point
#check GB18.DoubleStar.leaves_point
#print axioms GB18.DoubleStar.leaves_point
#check GB18.DoubleStar.charges
#print axioms GB18.DoubleStar.charges
#check GB18.DoubleStar.charges_eq
#print axioms GB18.DoubleStar.charges_eq
#check GB18.DoubleStar.stars_sum
#print axioms GB18.DoubleStar.stars_sum
#check GB18.DoubleStar.four_sum
#print axioms GB18.DoubleStar.four_sum
#check GB18.DoubleStar.tree_budget
#print axioms GB18.DoubleStar.tree_budget
#check GB18.DoubleStar.rect_bound_twenty
#print axioms GB18.DoubleStar.rect_bound_twenty
#check GB18.DoubleStar.rect_real_twenty
#print axioms GB18.DoubleStar.rect_real_twenty
#check GB18.DoubleStar.branch_count_twenty
#print axioms GB18.DoubleStar.branch_count_twenty
#check GB18.DoubleStar.branch_total_twenty
#print axioms GB18.DoubleStar.branch_total_twenty
#check GB18.DoubleStar.total_by_labels_twenty
#print axioms GB18.DoubleStar.total_by_labels_twenty
#check GB18.DoubleStar.joint_upper_twenty
#print axioms GB18.DoubleStar.joint_upper_twenty
#check GB18.DoubleStar.cross_rect
#print axioms GB18.DoubleStar.cross_rect
#check GB18.DoubleStar.short_incompatible
#print axioms GB18.DoubleStar.short_incompatible
#check GB18.DoubleStar.no_ordered_short
#print axioms GB18.DoubleStar.no_ordered_short
#check GB18.DoubleStar.within_free
#print axioms GB18.DoubleStar.within_free
#check GB18.Modular.sorted_partition
#print axioms GB18.Modular.sorted_partition
#check GB18.Modular.pair_cut
#print axioms GB18.Modular.pair_cut
#check GB18.Modular.outside_zero
#print axioms GB18.Modular.outside_zero
#check GB18.Modular.outside_large
#print axioms GB18.Modular.outside_large
#check GB18.Modular.outside_free
#print axioms GB18.Modular.outside_free
#check GB18.Modular.any_numbering_rank_nine
#print axioms GB18.Modular.any_numbering_rank_nine
#check GB18.Modular.sorted_pairs_nine
#print axioms GB18.Modular.sorted_pairs_nine
#check GB18.Modular.sorted_rank_nine
#print axioms GB18.Modular.sorted_rank_nine
#check GB18.Modular.pairSpace
#print axioms GB18.Modular.pairSpace
#check GB18.Modular.pair_le_short
#print axioms GB18.Modular.pair_le_short
#check GB18.Modular.pair_mem
#print axioms GB18.Modular.pair_mem
#check GB18.Phase.large_bin
#print axioms GB18.Phase.large_bin
#check GB18.Phase.signed_differences
#print axioms GB18.Phase.signed_differences
#check GB18.Phase.upper_bad
#print axioms GB18.Phase.upper_bad
#check GB18.Phase.upper_block
#print axioms GB18.Phase.upper_block
#check GB18.Phase.bad
#print axioms GB18.Phase.bad
#check GB18.Phase.two_bad
#print axioms GB18.Phase.two_bad
#check GB18.Phase.many_safe
#print axioms GB18.Phase.many_safe
#check GB18.Modular.allRows
#print axioms GB18.Modular.allRows
#check GB18.Modular.short_le_rows
#print axioms GB18.Modular.short_le_rows
#check GB18.Modular.rows_upper
#print axioms GB18.Modular.rows_upper
#check GB18.Modular.failure_forces_pairs
#print axioms GB18.Modular.failure_forces_pairs
#check GB18.Anchor.shell_cover
#print axioms GB18.Anchor.shell_cover
#check GB18.Anchor.nine_lower
#print axioms GB18.Anchor.nine_lower
#check GB18.Anchor.aggregate_impossible
#print axioms GB18.Anchor.aggregate_impossible
#check GB18.Anchor.SlopeFee
#print axioms GB18.Anchor.SlopeFee
#check GB18.Anchor.singleton_at_phases
#print axioms GB18.Anchor.singleton_at_phases
#check GB18.Anchor.singleton_short_slopes
#print axioms GB18.Anchor.singleton_short_slopes
#check GB18.Anchor.twenty_singleton
#print axioms GB18.Anchor.twenty_singleton
#check GB18.Anchor.shell_miss
#print axioms GB18.Anchor.shell_miss
#check GB18.Anchor.shell_size
#print axioms GB18.Anchor.shell_size
#check GB18.Anchor.thin_window
#print axioms GB18.Anchor.thin_window
#check GB18.Anchor.shell_blocked
#print axioms GB18.Anchor.shell_blocked
#check GB18.Anchor.shell_lower
#print axioms GB18.Anchor.shell_lower
#check GB18.Anchor.UniformFee
#print axioms GB18.Anchor.UniformFee
#check GB18.Anchor.singleton_of_uniform_fee
#print axioms GB18.Anchor.singleton_of_uniform_fee
#check GB18.Mesh.localForm
#print axioms GB18.Mesh.localForm
#check GB18.Mesh.corner_coordinates
#print axioms GB18.Mesh.corner_coordinates
#check GB18.Mesh.localForm_of_gridApprox
#print axioms GB18.Mesh.localForm_of_gridApprox
#check GB18.Mesh.localForm.extend
#print axioms GB18.Mesh.localForm.extend
#check GB18.Mesh.localForm.integral
#print axioms GB18.Mesh.localForm.integral
#check GB18.Mesh.localForm.size
#print axioms GB18.Mesh.localForm.size
#check GB18.Mesh.short_form
#print axioms GB18.Mesh.short_form
#check GB18.Mesh.centerOpen
#print axioms GB18.Mesh.centerOpen
#check GB18.Mesh.centered
#print axioms GB18.Mesh.centered
#check GB18.Mesh.jamb
#print axioms GB18.Mesh.jamb
#check GB18.Mesh.side
#print axioms GB18.Mesh.side
#check GB18.Mesh.defect
#print axioms GB18.Mesh.defect
#check GB18.Mesh.defect_bounds
#print axioms GB18.Mesh.defect_bounds
#check GB18.Mesh.side_complement
#print axioms GB18.Mesh.side_complement
#check GB18.Mesh.side_open
#print axioms GB18.Mesh.side_open
#check GB18.Mesh.side_mean
#print axioms GB18.Mesh.side_mean
#check GB18.Mesh.jamb_cross_mean
#print axioms GB18.Mesh.jamb_cross_mean
#check GB18.Mesh.defect_mean
#print axioms GB18.Mesh.defect_mean
#check GB18.Mesh.open_pair
#print axioms GB18.Mesh.open_pair
#check GB18.Mesh.centerOpen_subset
#print axioms GB18.Mesh.centerOpen_subset
#check GB18.Mesh.centered_pair
#print axioms GB18.Mesh.centered_pair
#check GB18.Mesh.probeCenter
#print axioms GB18.Mesh.probeCenter
#check GB18.Mesh.probe_x
#print axioms GB18.Mesh.probe_x
#check GB18.Mesh.probe_y
#print axioms GB18.Mesh.probe_y
#check GB18.Mesh.miss_integer
#print axioms GB18.Mesh.miss_integer
#check GB18.Mesh.probe_contradiction
#print axioms GB18.Mesh.probe_contradiction
#check GB18.Mesh.probe_ge_four
#print axioms GB18.Mesh.probe_ge_four
#check GB18.Mesh.probe_three
#print axioms GB18.Mesh.probe_three
#check GB18.Mesh.smallLift
#print axioms GB18.Mesh.smallLift
#check GB18.Mesh.offset
#print axioms GB18.Mesh.offset
#check GB18.Mesh.offset_spec
#print axioms GB18.Mesh.offset_spec
#check GB18.Mesh.offset_injective
#print axioms GB18.Mesh.offset_injective
#check GB18.Mesh.offset_real
#print axioms GB18.Mesh.offset_real
#check GB18.Mesh.midWindow
#print axioms GB18.Mesh.midWindow
#check GB18.Mesh.offset_hits
#print axioms GB18.Mesh.offset_hits
#check GB18.Mesh.offset_miss
#print axioms GB18.Mesh.offset_miss
#check GB18.Mesh.offset_card
#print axioms GB18.Mesh.offset_card
#check GB18.Mesh.smallLift_of_count
#print axioms GB18.Mesh.smallLift_of_count
#check GB18.Mesh.gridApprox
#print axioms GB18.Mesh.gridApprox
#check GB18.Mesh.gridApprox_of_pair
#print axioms GB18.Mesh.gridApprox_of_pair
#check GB18.Mesh.liftedGrid
#print axioms GB18.Mesh.liftedGrid
#check GB18.Mesh.liftedGrid.sub_three
#print axioms GB18.Mesh.liftedGrid.sub_three
#check GB18.Mesh.liftedGrid.tighten
#print axioms GB18.Mesh.liftedGrid.tighten
#check GB18.Mesh.liftRound
#print axioms GB18.Mesh.liftRound
#check GB18.Mesh.liftRound_error
#print axioms GB18.Mesh.liftRound_error
#check GB18.Mesh.liftRound_diff
#print axioms GB18.Mesh.liftRound_diff
#check GB18.Mesh.liftRound_box
#print axioms GB18.Mesh.liftRound_box
#check GB18.Mesh.liftRound_step
#print axioms GB18.Mesh.liftRound_step
#check GB18.Mesh.liftRound_limit
#print axioms GB18.Mesh.liftRound_limit
#check GB18.Mesh.liftRound_linear
#print axioms GB18.Mesh.liftRound_linear
#check GB18.Mesh.short_form_mod
#print axioms GB18.Mesh.short_form_mod
#check GB18.Mesh.cross_nonzero
#print axioms GB18.Mesh.cross_nonzero
#check GB18.Mesh.increase_band
#print axioms GB18.Mesh.increase_band
#check GB18.Mesh.large_or_unit_general
#print axioms GB18.Mesh.large_or_unit_general
#check GB18.Mesh.large_or_unit
#print axioms GB18.Mesh.large_or_unit
#check GB18.Multi.slope_side_average
#print axioms GB18.Multi.slope_side_average
#check GB18.Multi.slope_average_uncapped
#print axioms GB18.Multi.slope_average_uncapped
#check GB18.Multi.slope_integer_point
#print axioms GB18.Multi.slope_integer_point
#check GB18.Multi.slope_round
#print axioms GB18.Multi.slope_round
#check GB18.Multi.slope_box_count
#print axioms GB18.Multi.slope_box_count
#check GB18.Multi.slope_progression_cost
#print axioms GB18.Multi.slope_progression_cost
#check GB18.Multi.slope_linear_cost
#print axioms GB18.Multi.slope_linear_cost
#check GB18.Multi.slope_total_cost
#print axioms GB18.Multi.slope_total_cost
#check GB18.Multi.slope_entry_cost
#print axioms GB18.Multi.slope_entry_cost
#check GB18.Multi.slopeEntry
#print axioms GB18.Multi.slopeEntry
#check GB18.Multi.slope_entry_or_depth
#print axioms GB18.Multi.slope_entry_or_depth
#check GB18.Multi.slope_charge
#print axioms GB18.Multi.slope_charge
#check GB18.Multi.slope_outer_small
#print axioms GB18.Multi.slope_outer_small
#check GB18.Multi.slope_signed_step
#print axioms GB18.Multi.slope_signed_step
#check GB18.Multi.slope_inner_series
#print axioms GB18.Multi.slope_inner_series
#check GB18.Multi.slope_inner_room
#print axioms GB18.Multi.slope_inner_room
#check GB18.Multi.slope_signed_inside
#print axioms GB18.Multi.slope_signed_inside
#check GB18.Multi.slope_partition
#print axioms GB18.Multi.slope_partition
#check GB18.Multi.slope_sum_bound
#print axioms GB18.Multi.slope_sum_bound
#check GB18.Multi.slope_difference
#print axioms GB18.Multi.slope_difference
#check GB18.Multi.SlopeMark
#print axioms GB18.Multi.SlopeMark
#check GB18.Multi.slope_mark
#print axioms GB18.Multi.slope_mark
#check GB18.Multi.slope_mark_all
#print axioms GB18.Multi.slope_mark_all
#check GB18.Multi.SlopeMark.bound
#print axioms GB18.Multi.SlopeMark.bound
#check GB18.Multi.SlopeMark.identify
#print axioms GB18.Multi.SlopeMark.identify
#check GB18.Multi.SlopeMark.span
#print axioms GB18.Multi.SlopeMark.span
#check GB18.Multi.slope_size_interval
#print axioms GB18.Multi.slope_size_interval
#check GB18.Multi.slope_medium_lower
#print axioms GB18.Multi.slope_medium_lower
#check GB18.Multi.slope_ordered_lower
#print axioms GB18.Multi.slope_ordered_lower
#check GB18.Multi.slope_pair_lower
#print axioms GB18.Multi.slope_pair_lower
#check GB18.Multi.slope_short_edge
#print axioms GB18.Multi.slope_short_edge
#check GB18.Multi.outer
#print axioms GB18.Multi.outer
#check GB18.Multi.slope_outer_count
#print axioms GB18.Multi.slope_outer_count
#check GB18.Multi.slope_outer_medium
#print axioms GB18.Multi.slope_outer_medium
#check GB18.Multi.slope_entry_nonzero
#print axioms GB18.Multi.slope_entry_nonzero
#check GB18.Multi.slope_phase_inj
#print axioms GB18.Multi.slope_phase_inj
#check GB18.Multi.slope_phase_count
#print axioms GB18.Multi.slope_phase_count
#check GB18.Multi.slope_missing_shift
#print axioms GB18.Multi.slope_missing_shift
#check GB18.Multi.slope_crowding
#print axioms GB18.Multi.slope_crowding
#check GB18.Multi.slope_no_repeat
#print axioms GB18.Multi.slope_no_repeat
#check GB18.Multi.slope_branch_bound
#print axioms GB18.Multi.slope_branch_bound
#check GB18.Multi.outerSide
#print axioms GB18.Multi.outerSide
#check GB18.Multi.innerSide
#print axioms GB18.Multi.innerSide
#check GB18.Multi.slope_sign
#print axioms GB18.Multi.slope_sign
#check GB18.Multi.slope_sign_sq
#print axioms GB18.Multi.slope_sign_sq
#check GB18.Multi.slope_outer_split
#print axioms GB18.Multi.slope_outer_split
#check GB18.Multi.slope_inner_split
#print axioms GB18.Multi.slope_inner_split
#check GB18.Multi.slopeStart
#print axioms GB18.Multi.slopeStart
#check GB18.Multi.slopeStart_good
#print axioms GB18.Multi.slopeStart_good
#check GB18.Multi.slopeStart_sep
#print axioms GB18.Multi.slopeStart_sep
#check GB18.Multi.slopeStart_inj
#print axioms GB18.Multi.slopeStart_inj
#check GB18.Multi.slope_pair_tally
#print axioms GB18.Multi.slope_pair_tally
#check GB18.Assembly.triple
#print axioms GB18.Assembly.triple
#check GB18.Triangle.aligned
#print axioms GB18.Triangle.aligned
#check GB18.Triangle.target
#print axioms GB18.Triangle.target
#check GB18.Triangle.half
#print axioms GB18.Triangle.half
#check GB18.Triangle.signed_hit
#print axioms GB18.Triangle.signed_hit
#check GB18.Triangle.signed_miss
#print axioms GB18.Triangle.signed_miss
#check GB18.Triangle.box_sub
#print axioms GB18.Triangle.box_sub
#check GB18.Triangle.boxes_disjoint
#print axioms GB18.Triangle.boxes_disjoint
#check GB18.Triangle.halves_disjoint
#print axioms GB18.Triangle.halves_disjoint
#check GB18.Review.first_strict_half
#print axioms GB18.Review.first_strict_half
#check GB18.Review.zero_pair_half
#print axioms GB18.Review.zero_pair_half
#check GB18.Review.nine_cutoff
#print axioms GB18.Review.nine_cutoff
#check GB18.Triangle.ph
#print axioms GB18.Triangle.ph
#check GB18.Triangle.between
#print axioms GB18.Triangle.between
#check GB18.Triangle.box
#print axioms GB18.Triangle.box
#check GB18.Triangle.sign_cases
#print axioms GB18.Triangle.sign_cases
#check GB18.Triangle.from_center
#print axioms GB18.Triangle.from_center
#check GB18.Triangle.box_lower
#print axioms GB18.Triangle.box_lower
#check GB18.Triangle.half_bound
#print axioms GB18.Triangle.half_bound
#check GB18.Triangle.flip
#print axioms GB18.Triangle.flip
#check GB18.Triangle.triangle_bound
#print axioms GB18.Triangle.triangle_bound
#check GB18.Triangle.unit_resonance
#print axioms GB18.Triangle.unit_resonance
#check GB18.Multi.SlopeMark.mk
#print axioms GB18.Multi.SlopeMark.mk
#check GB18.Multi.SlopeMark.sol
#print axioms GB18.Multi.SlopeMark.sol
#check GB18.Multi.SlopeMark.det
#print axioms GB18.Multi.SlopeMark.det
#check GB18.Multi.SlopeMark.left
#print axioms GB18.Multi.SlopeMark.left
#check GB18.Multi.SlopeMark.right
#print axioms GB18.Multi.SlopeMark.right
#check GB18.Multi.SlopeMark.good
#print axioms GB18.Multi.SlopeMark.good
#check GB18.Multi.SlopeMark.lo
#print axioms GB18.Multi.SlopeMark.lo
#check GB18.Multi.SlopeMark.hi
#print axioms GB18.Multi.SlopeMark.hi
