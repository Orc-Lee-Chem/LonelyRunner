import R9MultiTwenty
import BandSpace
import BandAverage
import Chord
import SampleBound
import PairProbe
import ProbeAverage
import ProbeCombo
import TwoSpecial
import FarCount
import FarUpper
import FarCore

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- BandSpace
#check GB18.Band.band.scale
#check GB18.Band.band.add
#check GB18.Band.band.sub
#check GB18.Band.band_sum
#check GB18.Band.band.mul
#check GB18.Band.band_atom
#check GB18.Band.band_D
#check GB18.Band.band_C
#check GB18.Band.band_mass
#check GB18.Band.band_edge
#check GB18.Band.band_major
#print axioms GB18.Band.band.scale
#print axioms GB18.Band.band.add
#print axioms GB18.Band.band.sub
#print axioms GB18.Band.band_sum
#print axioms GB18.Band.band.mul
#print axioms GB18.Band.band_atom
#print axioms GB18.Band.band_D
#print axioms GB18.Band.band_C
#print axioms GB18.Band.band_mass
#print axioms GB18.Band.band_edge
#print axioms GB18.Band.band_major

-- BandAverage
#check GB18.Band.agree_loc
#check GB18.Band.agree_grid
#check GB18.Band.band.mean
#print axioms GB18.Band.agree_loc
#print axioms GB18.Band.agree_grid
#print axioms GB18.Band.band.mean

-- Chord
#check GB18.Band.amp_mul
#check GB18.Band.amp_value
#check GB18.Band.e_real
#check GB18.Band.e_amp
#check GB18.Band.mass_sine
#check GB18.Band.folded_mem
#check GB18.Band.sin_sq_abs
#check GB18.Band.sin_folded
#check GB18.Band.pi_upper
#check GB18.Band.lower_short
#check GB18.Band.lower_long
#check GB18.Band.lower_mass
#print axioms GB18.Band.amp_mul
#print axioms GB18.Band.amp_value
#print axioms GB18.Band.e_real
#print axioms GB18.Band.e_amp
#print axioms GB18.Band.mass_sine
#print axioms GB18.Band.folded_mem
#print axioms GB18.Band.sin_sq_abs
#print axioms GB18.Band.sin_folded
#print axioms GB18.Band.pi_upper
#print axioms GB18.Band.lower_short
#print axioms GB18.Band.lower_long
#print axioms GB18.Band.lower_mass

-- SampleBound
#check GB18.Band.score_bound
#print axioms GB18.Band.score_bound

-- PairProbe
#check GB18.Band.mass_total
#check GB18.Band.soft_bounds
#check GB18.Band.hard_nonneg
#check GB18.Band.hard_inside
#check GB18.Band.sample_score
#check GB18.Band.mean_bound
#check GB18.Band.soft_band
#check GB18.Band.hard_band
#check GB18.Band.joint_band
#print axioms GB18.Band.mass_total
#print axioms GB18.Band.soft_bounds
#print axioms GB18.Band.hard_nonneg
#print axioms GB18.Band.hard_inside
#print axioms GB18.Band.sample_score
#print axioms GB18.Band.mean_bound
#print axioms GB18.Band.soft_band
#print axioms GB18.Band.hard_band
#print axioms GB18.Band.joint_band

-- ProbeAverage
#check GB18.Band.phase_eq
#check GB18.Band.phase_add
#check GB18.Band.G_mean
#check GB18.Band.H_mean
#check GB18.Band.HG_mean
#check GB18.Band.H_hit
#check GB18.Band.H_nonneg
#check GB18.Band.W_bounds
#check GB18.Band.free_weaken
#check GB18.Band.W_total
#check GB18.Band.W_loss
#check GB18.Band.W_silent
#print axioms GB18.Band.phase_eq
#print axioms GB18.Band.phase_add
#print axioms GB18.Band.G_mean
#print axioms GB18.Band.H_mean
#print axioms GB18.Band.HG_mean
#print axioms GB18.Band.H_hit
#print axioms GB18.Band.H_nonneg
#print axioms GB18.Band.W_bounds
#print axioms GB18.Band.free_weaken
#print axioms GB18.Band.W_total
#print axioms GB18.Band.W_loss
#print axioms GB18.Band.W_silent

-- ProbeCombo
#check GB18.Band.arc_phase
#check GB18.Band.point_weight
#check GB18.Band.triple_combo
#print axioms GB18.Band.arc_phase
#print axioms GB18.Band.point_weight
#print axioms GB18.Band.triple_combo

-- TwoSpecial
#check GB18.Band.small_coeff
#check GB18.Band.triple_special
#check GB18.Band.split_special
#check GB18.Band.at_most_one
#check GB18.Band.special_card
#check GB18.Band.pair_cap
#print axioms GB18.Band.small_coeff
#print axioms GB18.Band.triple_special
#print axioms GB18.Band.split_special
#print axioms GB18.Band.at_most_one
#print axioms GB18.Band.special_card
#print axioms GB18.Band.pair_cap

-- FarCount
#check GB18.Multi.pair_count
#check GB18.Multi.eleven_point
#check GB18.Multi.eleven_lower
#check GB18.Multi.triple_split
#print axioms GB18.Multi.pair_count
#print axioms GB18.Multi.eleven_point
#print axioms GB18.Multi.eleven_lower
#print axioms GB18.Multi.triple_split

-- FarUpper
#check GB18.Multi.far_pair_lower
#check GB18.Multi.far_third_line
#check GB18.Multi.far_triple_upper
#print axioms GB18.Multi.far_pair_lower
#print axioms GB18.Multi.far_third_line
#print axioms GB18.Multi.far_triple_upper

-- FarCore
#check GB18.Multi.twenty_far_shift
#check GB18.Multi.twenty_far_core
#print axioms GB18.Multi.twenty_far_shift
#print axioms GB18.Multi.twenty_far_core
