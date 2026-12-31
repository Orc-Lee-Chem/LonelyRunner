import R9MultiRank
import BernoulliMask
import ChebyshevMask
import BernoulliBand
import BernoulliBound
import BernoulliCore
import SparseLabels
import SparseRankCore

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- BernoulliMask
#check GB18.Blend.diff_shift
#check GB18.Blend.lift_empty
#check GB18.Blend.lift_insert
#check GB18.Blend.lift_interval
#check GB18.Blend.lift_product
#print axioms GB18.Blend.diff_shift
#print axioms GB18.Blend.lift_empty
#print axioms GB18.Blend.lift_insert
#print axioms GB18.Blend.lift_interval
#print axioms GB18.Blend.lift_product

-- ChebyshevMask
#check GB18.Blend.poly_diff
#check GB18.Blend.diff_zero
#check GB18.Blend.T_eval
#check GB18.Blend.T_degree
#check GB18.Blend.T_cos
#check GB18.Blend.cheb_growth
#check GB18.Blend.cheb_small
#check GB18.Blend.ramp_degree
#check GB18.Blend.ramp_interval
#check GB18.Blend.ramp_growth
#check GB18.Blend.cheb_approx
#print axioms GB18.Blend.poly_diff
#print axioms GB18.Blend.diff_zero
#print axioms GB18.Blend.T_eval
#print axioms GB18.Blend.T_degree
#print axioms GB18.Blend.T_cos
#print axioms GB18.Blend.cheb_growth
#print axioms GB18.Blend.cheb_small
#print axioms GB18.Blend.ramp_degree
#print axioms GB18.Blend.ramp_interval
#print axioms GB18.Blend.ramp_growth
#print axioms GB18.Blend.cheb_approx

-- BernoulliBand
#check GB18.Blend.lift_average
#check GB18.Blend.sparse_cap_cost
#print axioms GB18.Blend.lift_average
#print axioms GB18.Blend.sparse_cap_cost

-- BernoulliBound
#check GB18.Blend.sparse_total
#check GB18.Blend.sparse_obstruction
#print axioms GB18.Blend.sparse_total
#print axioms GB18.Blend.sparse_obstruction

-- BernoulliCore
#check GB18.Multi.sparse_mask_obstruction
#check GB18.Multi.sparse_mask_budget
#check GB18.Multi.cheb_core
#print axioms GB18.Multi.sparse_mask_obstruction
#print axioms GB18.Multi.sparse_mask_budget
#print axioms GB18.Multi.cheb_core

-- SparseLabels
#check GB18.Label.sparse_flat_away
#check GB18.Label.sparse_dimension_cut
#print axioms GB18.Label.sparse_flat_away
#print axioms GB18.Label.sparse_dimension_cut

-- SparseRankCore
#check GB18.Multi.cheb_corank_core
#check GB18.Multi.sparse_rank_obstruction
#print axioms GB18.Multi.cheb_corank_core
#print axioms GB18.Multi.sparse_rank_obstruction
