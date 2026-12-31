import R9Multi
import SparseTriples
import ShortSupports
import RankSupport
import BoxMeans
import BoxWindow
import BoxTransport
import BoxCore

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- SparseTriples
#check GB18.Multi.mixed_upper
#check GB18.Multi.sparse_cap
#check GB18.Multi.many_short
#check GB18.Multi.sparse_core
#print axioms GB18.Multi.mixed_upper
#print axioms GB18.Multi.sparse_cap
#print axioms GB18.Multi.many_short
#print axioms GB18.Multi.sparse_core

-- ShortSupports
#check GB18.Multi.cubic_min
#check GB18.Multi.cubic_nat
#check GB18.Multi.short_lower
#check GB18.Multi.exceptional_count
#check GB18.Multi.support_bound
#check GB18.Multi.support_core
#print axioms GB18.Multi.cubic_min
#print axioms GB18.Multi.cubic_nat
#print axioms GB18.Multi.short_lower
#print axioms GB18.Multi.exceptional_count
#print axioms GB18.Multi.support_bound
#print axioms GB18.Multi.support_core

-- RankSupport
#check GB18.Multi.support_from_rank
#check GB18.Multi.row_sparsity
#check GB18.Multi.row_witness
#check GB18.Multi.triples_rank
#check GB18.Multi.low_rank_core
#print axioms GB18.Multi.support_from_rank
#print axioms GB18.Multi.row_sparsity
#print axioms GB18.Multi.row_witness
#print axioms GB18.Multi.triples_rank
#print axioms GB18.Multi.low_rank_core

-- BoxMeans
#check GB18.Mesh.independentBox.reduce
#check GB18.Mesh.box_product
#check GB18.Mesh.center_error
#check GB18.Mesh.glow_mean
#check GB18.Mesh.rim_mean
#check GB18.Mesh.glow_nonneg
#check GB18.Mesh.rim_nonneg
#check GB18.Mesh.glow_outside
#print axioms GB18.Mesh.independentBox.reduce
#print axioms GB18.Mesh.box_product
#print axioms GB18.Mesh.center_error
#print axioms GB18.Mesh.glow_mean
#print axioms GB18.Mesh.rim_mean
#print axioms GB18.Mesh.glow_nonneg
#print axioms GB18.Mesh.rim_nonneg
#print axioms GB18.Mesh.glow_outside

-- BoxWindow
#check GB18.Mesh.joint_sum
#check GB18.Mesh.missing_sum
#check GB18.Mesh.weighted_bad
#check GB18.Mesh.joint_nonneg
#check GB18.Mesh.missing_nonneg
#check GB18.Mesh.miss_point
#check GB18.Mesh.box_window
#print axioms GB18.Mesh.joint_sum
#print axioms GB18.Mesh.missing_sum
#print axioms GB18.Mesh.weighted_bad
#print axioms GB18.Mesh.joint_nonneg
#print axioms GB18.Mesh.missing_nonneg
#print axioms GB18.Mesh.miss_point
#print axioms GB18.Mesh.box_window

-- BoxTransport
#check GB18.Mesh.generate_error
#check GB18.Mesh.box_transport
#check GB18.Mesh.clear_box
#print axioms GB18.Mesh.generate_error
#print axioms GB18.Mesh.box_transport
#print axioms GB18.Mesh.clear_box

-- BoxCore
#check GB18.Multi.box_budget
#check GB18.Multi.box_phase
#check GB18.Multi.box_core
#print axioms GB18.Multi.box_budget
#print axioms GB18.Multi.box_phase
#print axioms GB18.Multi.box_core
