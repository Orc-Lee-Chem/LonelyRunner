import R9MultiFold
import MixedRectangle
import BranchWidth
import AxisOrder
import PrimitiveSlope
import BranchCount
import IsolatedSlopes
import JointCoordinates
import JointProgression
import JointBound

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- MixedRectangle
#check GB18.Mesh.rect_two
#check GB18.Mesh.rect_bound
#check GB18.Mesh.rect_real
#print axioms GB18.Mesh.rect_two
#print axioms GB18.Mesh.rect_bound
#print axioms GB18.Mesh.rect_real

-- BranchWidth
#check GB18.Multi.branch_bounds
#check GB18.Multi.centered_ratio
#check GB18.Multi.short_decomposition
#check GB18.Multi.branch_free
#print axioms GB18.Multi.branch_bounds
#print axioms GB18.Multi.centered_ratio
#print axioms GB18.Multi.short_decomposition
#print axioms GB18.Multi.branch_free

-- AxisOrder
#check GB18.Multi.cancel_integer
#check GB18.Multi.axis_pair_exact
#check GB18.Multi.axis_pair_order
#print axioms GB18.Multi.cancel_integer
#print axioms GB18.Multi.axis_pair_exact
#print axioms GB18.Multi.axis_pair_order

-- PrimitiveSlope
#check GB18.Multi.axis_signed
#check GB18.Multi.primitive_relation
#check GB18.Multi.primitive_slope
#print axioms GB18.Multi.axis_signed
#print axioms GB18.Multi.primitive_relation
#print axioms GB18.Multi.primitive_slope

-- BranchCount
#check GB18.Multi.branch_frequency
#check GB18.Multi.branch_hit
#check GB18.Multi.branch_count
#print axioms GB18.Multi.branch_frequency
#print axioms GB18.Multi.branch_hit
#print axioms GB18.Multi.branch_count

-- IsolatedSlopes
#check GB18.Multi.one_exception
#check GB18.Multi.isolated_slopes
#check GB18.Multi.rank_two_slopes
#print axioms GB18.Multi.one_exception
#print axioms GB18.Multi.isolated_slopes
#print axioms GB18.Multi.rank_two_slopes

-- JointCoordinates
#check GB18.Multi.bad_point_iff
#check GB18.Multi.negate_bad
#check GB18.Multi.signed_bad_iff
#check GB18.Multi.bad_diameter
#check GB18.Multi.bad_unique
#check GB18.Multi.bad_solution
#check GB18.Multi.pair_label
#check GB18.Multi.label_span
#print axioms GB18.Multi.bad_point_iff
#print axioms GB18.Multi.negate_bad
#print axioms GB18.Multi.signed_bad_iff
#print axioms GB18.Multi.bad_diameter
#print axioms GB18.Multi.bad_unique
#print axioms GB18.Multi.bad_solution
#print axioms GB18.Multi.pair_label
#print axioms GB18.Multi.label_span

-- JointProgression
#check GB18.Multi.branch_steps
#check GB18.Multi.step_sandwich
#check GB18.Multi.step_points
#check GB18.Multi.branch_interval
#print axioms GB18.Multi.branch_steps
#print axioms GB18.Multi.step_sandwich
#print axioms GB18.Multi.step_points
#print axioms GB18.Multi.branch_interval

-- JointBound
#check GB18.Multi.labels_card
#check GB18.Multi.branch_total
#check GB18.Multi.total_by_labels
#check GB18.Multi.joint_upper
#check GB18.Multi.rank_two_joint
#print axioms GB18.Multi.labels_card
#print axioms GB18.Multi.branch_total
#print axioms GB18.Multi.total_by_labels
#print axioms GB18.Multi.joint_upper
#print axioms GB18.Multi.rank_two_joint
