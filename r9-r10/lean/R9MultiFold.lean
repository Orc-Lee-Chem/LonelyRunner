import R9MultiContinue
import PairThirty
import DoubleSurplus
import SingletonThirty
import Consecutive
import CircularSpacing
import FoldedPhase
import FoldedWindow
import FoldedCore
import ShortScale
import ShortAxis

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- PairThirty
#check GB18.Multi.thirty_outside
#check GB18.Multi.lone_column_thirty
#print axioms GB18.Multi.thirty_outside
#print axioms GB18.Multi.lone_column_thirty

-- DoubleSurplus
#check GB18.Multi.double_excess
#print axioms GB18.Multi.double_excess

-- SingletonThirty
#check GB18.Multi.singleton_thirty
#check GB18.Multi.rank_two_thirty
#print axioms GB18.Multi.singleton_thirty
#print axioms GB18.Multi.rank_two_thirty

-- Consecutive
#check GB18.Multi.step_nonzero
#check GB18.Multi.progression_escape
#check GB18.Multi.consecutive_escape
#print axioms GB18.Multi.step_nonzero
#print axioms GB18.Multi.progression_escape
#print axioms GB18.Multi.consecutive_escape

-- CircularSpacing
#check GB18.Multi.span_count
#check GB18.Multi.spacing_count
#check GB18.Multi.spacing_pin
#print axioms GB18.Multi.span_count
#print axioms GB18.Multi.spacing_count
#print axioms GB18.Multi.spacing_pin

-- FoldedPhase
#check GB18.Multi.extra_phase
#check GB18.Multi.drift_forbidden
#check GB18.Multi.impossible_tight
#print axioms GB18.Multi.extra_phase
#print axioms GB18.Multi.drift_forbidden
#print axioms GB18.Multi.impossible_tight

-- FoldedWindow
#check GB18.Multi.escape_near
#check GB18.Multi.near_center
#check GB18.Multi.covered_tight
#print axioms GB18.Multi.escape_near
#print axioms GB18.Multi.near_center
#print axioms GB18.Multi.covered_tight

-- FoldedCore
#check GB18.Multi.choose_drift
#check GB18.Multi.singleton_folded
#check GB18.Multi.rank_two_fold
#print axioms GB18.Multi.choose_drift
#print axioms GB18.Multi.singleton_folded
#print axioms GB18.Multi.rank_two_fold

-- ShortScale
#check GB18.Multi.scale_unit
#check GB18.Multi.scale_clear
#check GB18.Multi.lift_nonfree
#print axioms GB18.Multi.scale_unit
#print axioms GB18.Multi.scale_clear
#print axioms GB18.Multi.lift_nonfree

-- ShortAxis
#check GB18.Multi.short_hub
#check GB18.Multi.short_axis
#check GB18.Multi.rank_two_axis
#print axioms GB18.Multi.short_hub
#print axioms GB18.Multi.short_axis
#print axioms GB18.Multi.rank_two_axis
