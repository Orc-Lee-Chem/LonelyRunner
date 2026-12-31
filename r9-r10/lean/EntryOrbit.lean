import Stationary
import TenClock
import CcrNineteen

/- Aggregate audit: types and transitive axiom footprints. -/
#check GB18.ChenR10.marks
#print axioms GB18.ChenR10.marks
#check GB18.ChenR10.center
#print axioms GB18.ChenR10.center
#check GB18.ChenR10.mark_step
#print axioms GB18.ChenR10.mark_step
#check GB18.ChenR10.mark_fixed
#print axioms GB18.ChenR10.mark_fixed
#check GB18.ChenR10.tag_injective
#print axioms GB18.ChenR10.tag_injective
#check GB18.ChenR10.tag_diff
#print axioms GB18.ChenR10.tag_diff
#check GB18.ChenR10.marks_bound
#print axioms GB18.ChenR10.marks_bound
#check GB18.ChenR10.marks_exact
#print axioms GB18.ChenR10.marks_exact
#check GB18.ChenR10.marks_cost
#print axioms GB18.ChenR10.marks_cost
#check GB18.ChenR10.good
#print axioms GB18.ChenR10.good
#check GB18.ChenR10.count_marks
#print axioms GB18.ChenR10.count_marks
#check GB18.ChenR10.count_center
#print axioms GB18.ChenR10.count_center
#check GB18.ChenR10.isolate_unique
#print axioms GB18.ChenR10.isolate_unique
#check GB18.ChenR10.empty_good
#print axioms GB18.ChenR10.empty_good
#check GB18.ChenR10.bounded_good
#print axioms GB18.ChenR10.bounded_good
#check GB18.ChenR10.eleven_rat
#print axioms GB18.ChenR10.eleven_rat
#check GB18.ChenR10.real_gap
#print axioms GB18.ChenR10.real_gap
#check GB18.ChenR10.eleven_gap
#print axioms GB18.ChenR10.eleven_gap
#check GB18.ChenR10.circle_gap
#print axioms GB18.ChenR10.circle_gap
#check GB18.ChenR10.eleven_speeds
#print axioms GB18.ChenR10.eleven_speeds
#check GB18.ChenR10.near
#print axioms GB18.ChenR10.near
#check GB18.ChenR10.prime_nineteen
#print axioms GB18.ChenR10.prime_nineteen
#check GB18.ChenR10.near_zero
#print axioms GB18.ChenR10.near_zero
#check GB18.ChenR10.near_scale
#print axioms GB18.ChenR10.near_scale
#check GB18.ChenR10.stretch
#print axioms GB18.ChenR10.stretch
#check GB18.ChenR10.all_near
#print axioms GB18.ChenR10.all_near
#check GB18.ChenR10.unit_transfer
#print axioms GB18.ChenR10.unit_transfer
#check GB18.ChenR10.transfer
#print axioms GB18.ChenR10.transfer
#check GB18.Orbit.scale_error
#print axioms GB18.Orbit.scale_error
#check GB18.Orbit.position_error
#print axioms GB18.Orbit.position_error
#check GB18.Orbit.gap_or_packed
#print axioms GB18.Orbit.gap_or_packed
#check GB18.Orbit.signed_twenty
#print axioms GB18.Orbit.signed_twenty
#check GB18.Orbit.pair_budget
#print axioms GB18.Orbit.pair_budget
#check GB18.Orbit.orbit_phase
#print axioms GB18.Orbit.orbit_phase
#check GB18.Orbit.translate_grid
#print axioms GB18.Orbit.translate_grid
#check GB18.Orbit.directed_grid
#print axioms GB18.Orbit.directed_grid
#check GB18.Orbit.CleanPair
#print axioms GB18.Orbit.CleanPair
#check GB18.Orbit.pair_exception
#print axioms GB18.Orbit.pair_exception
#check GB18.Orbit.scaled
#print axioms GB18.Orbit.scaled
#check GB18.Orbit.label_eq
#print axioms GB18.Orbit.label_eq
#check GB18.Orbit.orbitIndex
#print axioms GB18.Orbit.orbitIndex
#check GB18.Orbit.packedSet
#print axioms GB18.Orbit.packedSet
#check GB18.Orbit.packed_count
#print axioms GB18.Orbit.packed_count
#check GB18.Orbit.primitive_offsets
#print axioms GB18.Orbit.primitive_offsets
#check GB18.Orbit.normalize_fold
#print axioms GB18.Orbit.normalize_fold
#check GB18.Orbit.index_fixed
#print axioms GB18.Orbit.index_fixed
#check GB18.Orbit.debt_match
#print axioms GB18.Orbit.debt_match
#check GB18.Orbit.packed_rigid
#print axioms GB18.Orbit.packed_rigid
#check GB18.Orbit.Packed
#print axioms GB18.Orbit.Packed
#check GB18.Orbit.Walk
#print axioms GB18.Orbit.Walk
#check GB18.Orbit.walk_exists
#print axioms GB18.Orbit.walk_exists
#check GB18.Orbit.lengthAt
#print axioms GB18.Orbit.lengthAt
#check GB18.Orbit.debt
#print axioms GB18.Orbit.debt
#check GB18.Orbit.length_inc
#print axioms GB18.Orbit.length_inc
#check GB18.Orbit.debt_inc
#print axioms GB18.Orbit.debt_inc
#check GB18.Orbit.no_repeat
#print axioms GB18.Orbit.no_repeat
#check GB18.Orbit.visits
#print axioms GB18.Orbit.visits
#check GB18.Orbit.debt_unit
#print axioms GB18.Orbit.debt_unit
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
#check GB18.Ratio.stationary_schedule
#print axioms GB18.Ratio.stationary_schedule
#check GB18.Ratio.infinite_of_schedules
#print axioms GB18.Ratio.infinite_of_schedules
#check GB18.Ratio.constant051
#print axioms GB18.Ratio.constant051
#check GB18.Ratio.constant050
#print axioms GB18.Ratio.constant050
#check GB18.Ratio.infinite051
#print axioms GB18.Ratio.infinite051
#check GB18.Ratio.infinite050
#print axioms GB18.Ratio.infinite050
#check GB18.Ten.reject_shifts
#print axioms GB18.Ten.reject_shifts
#check GB18.Ten.shifted_strip
#print axioms GB18.Ten.shifted_strip
#check GB18.Ten.collect_strips
#print axioms GB18.Ten.collect_strips
#check GB18.Ten.cap
#print axioms GB18.Ten.cap
#check GB18.Ten.clean_budget
#print axioms GB18.Ten.clean_budget
#check GB18.Ten.Far
#print axioms GB18.Ten.Far
#check GB18.Ten.crossCenter
#print axioms GB18.Ten.crossCenter
#check GB18.Ten.cross_fixed
#print axioms GB18.Ten.cross_fixed
#check GB18.Ten.clear_of_far
#print axioms GB18.Ten.clear_of_far
#check GB18.Ten.bounded_coefficient
#print axioms GB18.Ten.bounded_coefficient
#check GB18.Ten.ten_and_one
#print axioms GB18.Ten.ten_and_one
#check GB18.Ten.signed_grid
#print axioms GB18.Ten.signed_grid
#check GB18.Ten.pair_budget
#print axioms GB18.Ten.pair_budget
#check GB18.Ten.gap_phase
#print axioms GB18.Ten.gap_phase
#check GB18.Ten.Covered
#print axioms GB18.Ten.Covered
#check GB18.Ten.forward_cover
#print axioms GB18.Ten.forward_cover
#check GB18.Ten.balance
#print axioms GB18.Ten.balance
#check GB18.Ten.Clear
#print axioms GB18.Ten.Clear
#check GB18.Ten.after_short
#print axioms GB18.Ten.after_short
#check GB18.Ten.Inserts
#print axioms GB18.Ten.Inserts
#check GB18.Ten.split_step
#print axioms GB18.Ten.split_step
#check GB18.Ten.match_extras
#print axioms GB18.Ten.match_extras
#check GB18.Ten.added
#print axioms GB18.Ten.added
#check GB18.Ten.pack_added
#print axioms GB18.Ten.pack_added
#check GB18.Ten.select_three
#print axioms GB18.Ten.select_three
#check GB18.Ten.tones
#print axioms GB18.Ten.tones
#check GB18.Ten.tones_card
#print axioms GB18.Ten.tones_card
#check GB18.Ten.exclude_even
#print axioms GB18.Ten.exclude_even
#check GB18.Ten.pay_total
#print axioms GB18.Ten.pay_total
#check GB18.Ten.adjusted_anti
#print axioms GB18.Ten.adjusted_anti
#check GB18.Ten.one_turn
#print axioms GB18.Ten.one_turn
#check GB18.Ten.turn_repeat
#print axioms GB18.Ten.turn_repeat
#check GB18.Ten.height_spread
#print axioms GB18.Ten.height_spread
#check GB18.Ten.large_case
#print axioms GB18.Ten.large_case
#check GB18.Ten.large_coefficient
#print axioms GB18.Ten.large_coefficient
#check GB18.Ten.level
#print axioms GB18.Ten.level
#check GB18.Ten.ceiling_project
#print axioms GB18.Ten.ceiling_project
#check GB18.Ten.exclude_five
#print axioms GB18.Ten.exclude_five
#check GB18.Ten.flip
#print axioms GB18.Ten.flip
#check GB18.Ten.half_project
#print axioms GB18.Ten.half_project
#check GB18.Ten.dense_card
#print axioms GB18.Ten.dense_card
#check GB18.Ten.close_projection
#print axioms GB18.Ten.close_projection
#check GB18.Ten.exclude_middle
#print axioms GB18.Ten.exclude_middle
#check GB18.Ten.double_rotation
#print axioms GB18.Ten.double_rotation
#check GB18.Ten.mix_formula
#print axioms GB18.Ten.mix_formula
#check GB18.Ten.orbit_upper
#print axioms GB18.Ten.orbit_upper
#check GB18.Ten.pair_mixed
#print axioms GB18.Ten.pair_mixed
#check GB18.Ten.centered
#print axioms GB18.Ten.centered
#check GB18.Ten.drift_list
#print axioms GB18.Ten.drift_list
#check GB18.Ten.offset
#print axioms GB18.Ten.offset
#check GB18.Ten.score
#print axioms GB18.Ten.score
#check GB18.Ten.Next
#print axioms GB18.Ten.Next
#check GB18.Ten.next_exists
#print axioms GB18.Ten.next_exists
#check GB18.Ten.cost
#print axioms GB18.Ten.cost
#check GB18.Ten.next_bound
#print axioms GB18.Ten.next_bound
#check GB18.Ten.Pulse
#print axioms GB18.Ten.Pulse
#check GB18.Ten.sign
#print axioms GB18.Ten.sign
#check GB18.Ten.sign_int
#print axioms GB18.Ten.sign_int
#check GB18.Ten.sign_half
#print axioms GB18.Ten.sign_half
#check GB18.Ten.sign_odd_shift
#print axioms GB18.Ten.sign_odd_shift
#check GB18.Ten.signedCount
#print axioms GB18.Ten.signedCount
#check GB18.Ten.signed_upper
#print axioms GB18.Ten.signed_upper
#check GB18.Ten.signed_bound
#print axioms GB18.Ten.signed_bound
#check GB18.Ten.relative_rigid
#print axioms GB18.Ten.relative_rigid
#check GB18.Ten.label_unique
#print axioms GB18.Ten.label_unique
#check GB18.Ten.exclude_odd
#print axioms GB18.Ten.exclude_odd
#check GB18.Ten.Robust
#print axioms GB18.Ten.Robust
#check GB18.Ten.robust_grid
#print axioms GB18.Ten.robust_grid
#check GB18.Ten.translated_robust
#print axioms GB18.Ten.translated_robust
#check GB18.Ten.Frequent
#print axioms GB18.Ten.Frequent
#check GB18.Ten.Dense
#print axioms GB18.Ten.Dense
#check GB18.Ten.frequent_tours
#print axioms GB18.Ten.frequent_tours
#check GB18.Ten.frequent_witness
#print axioms GB18.Ten.frequent_witness
#check GB18.Ten.frequent_avoids
#print axioms GB18.Ten.frequent_avoids
#check GB18.Ten.extra_room
#print axioms GB18.Ten.extra_room
#check GB18.Ten.lift_gap
#print axioms GB18.Ten.lift_gap
#check GB18.Ten.Close
#print axioms GB18.Ten.Close
#check GB18.Ten.ten_spread
#print axioms GB18.Ten.ten_spread
#check GB18.Ten.sign_central
#print axioms GB18.Ten.sign_central
#check GB18.Ten.sign_outer
#print axioms GB18.Ten.sign_outer
#check GB18.Ten.three_identity
#print axioms GB18.Ten.three_identity
#check GB18.Ten.negative_third
#print axioms GB18.Ten.negative_third
#check GB18.Ten.mixed_fifth
#print axioms GB18.Ten.mixed_fifth
#check GB18.Ten.pair_fifth
#print axioms GB18.Ten.pair_fifth
#check GB18.Ten.Tour
#print axioms GB18.Ten.Tour
#check GB18.Ten.tour_exists
#print axioms GB18.Ten.tour_exists
#check GB18.Ten.height
#print axioms GB18.Ten.height
#check GB18.Ten.pay
#print axioms GB18.Ten.pay
#check GB18.Ten.pay_step
#print axioms GB18.Ten.pay_step
#check GB18.Ten.pay_mono
#print axioms GB18.Ten.pay_mono
#check GB18.Ten.height_step
#print axioms GB18.Ten.height_step
#check GB18.Ten.Periodic
#print axioms GB18.Ten.Periodic
#check GB18.Ten.orbitSum
#print axioms GB18.Ten.orbitSum
#check GB18.Ten.tone
#print axioms GB18.Ten.tone
#check GB18.Ten.tone_period
#print axioms GB18.Ten.tone_period
#check GB18.Ten.rotate
#print axioms GB18.Ten.rotate
#check GB18.Ten.cancel_shift
#print axioms GB18.Ten.cancel_shift
#check GB18.Ten.tone_shift
#print axioms GB18.Ten.tone_shift
#check GB18.Ten.tone_cancel
#print axioms GB18.Ten.tone_cancel
#check GB18.Ten.triple_cancel
#print axioms GB18.Ten.triple_cancel
#check GB18.Ten.score3
#print axioms GB18.Ten.score3
#check GB18.Ten.score_identity
#print axioms GB18.Ten.score_identity
#check GB18.Ten.triple_grid
#print axioms GB18.Ten.triple_grid
#check GB18.Ten.reject_triple
#print axioms GB18.Ten.reject_triple
#check GB18.Ratio.variable_chain
#print axioms GB18.Ratio.variable_chain
#check GB18.Ratio.initial_band
#print axioms GB18.Ratio.initial_band
#check GB18.Ratio.Schedule
#print axioms GB18.Ratio.Schedule
#check GB18.Ratio.band_of_schedule
#print axioms GB18.Ratio.band_of_schedule
#check GB18.Ratio.clock_of_schedule
#print axioms GB18.Ratio.clock_of_schedule
#check GB18.Ratio.five_steps
#print axioms GB18.Ratio.five_steps
#check GB18.Ratio.Step
#print axioms GB18.Ratio.Step
#check GB18.Ratio.variable_step
#print axioms GB18.Ratio.variable_step
#check GB18.Orbit.Walk.mk
#print axioms GB18.Orbit.Walk.mk
#check GB18.Orbit.Walk.w
#print axioms GB18.Orbit.Walk.w
#check GB18.Orbit.Walk.z
#print axioms GB18.Orbit.Walk.z
#check GB18.Orbit.Walk.mem
#print axioms GB18.Orbit.Walk.mem
#check GB18.Orbit.Walk.start
#print axioms GB18.Orbit.Walk.start
#check GB18.Orbit.Walk.base
#print axioms GB18.Orbit.Walk.base
#check GB18.Orbit.Walk.inc
#print axioms GB18.Orbit.Walk.inc
#check GB18.Ten.Clear.mk
#print axioms GB18.Ten.Clear.mk
#check GB18.Ten.Clear.direct
#print axioms GB18.Ten.Clear.direct
#check GB18.Ten.Clear.enter
#print axioms GB18.Ten.Clear.enter
#check GB18.Ten.Clear.leave
#print axioms GB18.Ten.Clear.leave
#check GB18.Ten.Tour.mk
#print axioms GB18.Ten.Tour.mk
#check GB18.Ten.Tour.N
#print axioms GB18.Ten.Tour.N
#check GB18.Ten.Tour.pos
#print axioms GB18.Ten.Tour.pos
#check GB18.Ten.Tour.w
#print axioms GB18.Ten.Tour.w
#check GB18.Ten.Tour.z
#print axioms GB18.Ten.Tour.z
#check GB18.Ten.Tour.zero
#print axioms GB18.Ten.Tour.zero
#check GB18.Ten.Tour.mem
#print axioms GB18.Ten.Tour.mem
#check GB18.Ten.Tour.move
#print axioms GB18.Ten.Tour.move
#check GB18.Ten.Tour.inj
#print axioms GB18.Ten.Tour.inj
#check GB18.Ten.Tour.repW
#print axioms GB18.Ten.Tour.repW
#check GB18.Ten.Tour.repZ
#print axioms GB18.Ten.Tour.repZ
#check GB18.Ratio.Step.mk
#print axioms GB18.Ratio.Step.mk
#check GB18.Ratio.Step.hq
#print axioms GB18.Ratio.Step.hq
#check GB18.Ratio.Step.hr
#print axioms GB18.Ratio.Step.hr
#check GB18.Ratio.Step.hl
#print axioms GB18.Ratio.Step.hl
#check GB18.Ratio.Step.hshort
#print axioms GB18.Ratio.Step.hshort
#check GB18.Ratio.Step.htake
#print axioms GB18.Ratio.Step.htake
#check GB18.Ratio.Step.hwing
#print axioms GB18.Ratio.Step.hwing
#check GB18.Ratio.Step.hlower
#print axioms GB18.Ratio.Step.hlower
#check GB18.Ratio.Step.hgap
#print axioms GB18.Ratio.Step.hgap
#check GB18.Ratio.Step.hupper
#print axioms GB18.Ratio.Step.hupper
