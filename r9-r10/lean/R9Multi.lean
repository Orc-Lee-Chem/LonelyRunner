import PrimeBlockSigned
import AxisCore
import ProductCore
import SixObstruction

/-! Local audit entry. All mathematics is in the imported modules. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- PrimeBlockTools
#check PrimeBlockTools.mem_integerWindow
#check PrimeBlockTools.integerWindow_card_bounds
#check PrimeBlockTools.gridResidue_lt
#check PrimeBlockTools.gridResidue_solution
#check PrimeBlockTools.solution_gridResidue
#check PrimeBlockTools.grid_witness_iff
#check PrimeBlockTools.eligibleGrid_eq_image
#check PrimeBlockTools.gridResidue_inj_window
#check PrimeBlockTools.eligibleGrid_card_bounds
#check PrimeBlockTools.rho_of_all_integers
#check PrimeBlockTools.exists_outside_discounted_union
#check PrimeBlockTools.cost_of_overlap
#check PrimeBlockTools.prime_block_of_overlap
#check PrimeBlockTools.exists_safe_phase
#check PrimeBlockTools.safe_phase_for_block
#check PrimeBlockTools.prime_block_reduction
#print axioms PrimeBlockTools.mem_integerWindow
#print axioms PrimeBlockTools.integerWindow_card_bounds
#print axioms PrimeBlockTools.gridResidue_lt
#print axioms PrimeBlockTools.gridResidue_solution
#print axioms PrimeBlockTools.solution_gridResidue
#print axioms PrimeBlockTools.grid_witness_iff
#print axioms PrimeBlockTools.eligibleGrid_eq_image
#print axioms PrimeBlockTools.gridResidue_inj_window
#print axioms PrimeBlockTools.eligibleGrid_card_bounds
#print axioms PrimeBlockTools.rho_of_all_integers
#print axioms PrimeBlockTools.exists_outside_discounted_union
#print axioms PrimeBlockTools.cost_of_overlap
#print axioms PrimeBlockTools.prime_block_of_overlap
#print axioms PrimeBlockTools.exists_safe_phase
#print axioms PrimeBlockTools.safe_phase_for_block
#print axioms PrimeBlockTools.prime_block_reduction

-- PrimeBlockSigned
#check PrimeBlockTools.signed_grid_lift
#print axioms PrimeBlockTools.signed_grid_lift

-- SixCount
#check GB18.Multi.positive_part
#check GB18.Multi.defect_support
#check GB18.Multi.defect_cap
#check GB18.Multi.six_point
#check GB18.Multi.heavy_subset
#check GB18.Multi.sum_cap
#check GB18.Multi.sharp_bound
#check GB18.Multi.balanced_arithmetic
#check GB18.Multi.many_heavy
#check GB18.Multi.many_six
#print axioms GB18.Multi.positive_part
#print axioms GB18.Multi.defect_support
#print axioms GB18.Multi.defect_cap
#print axioms GB18.Multi.six_point
#print axioms GB18.Multi.heavy_subset
#print axioms GB18.Multi.sum_cap
#print axioms GB18.Multi.sharp_bound
#print axioms GB18.Multi.balanced_arithmetic
#print axioms GB18.Multi.many_heavy
#print axioms GB18.Multi.many_six

-- SixGrid
#check GB18.Multi.hits_le
#check GB18.Multi.total_hits
#check GB18.Multi.cross_hits
#check GB18.Multi.grid_sub
#check GB18.Multi.grid_first
#check GB18.Multi.grid_cross
#check GB18.Multi.shift_cover
#check GB18.Multi.unit_cut_totals
#check GB18.Multi.vertical_heavy
#check GB18.Multi.vertical_six
#print axioms GB18.Multi.hits_le
#print axioms GB18.Multi.total_hits
#print axioms GB18.Multi.cross_hits
#print axioms GB18.Multi.grid_sub
#print axioms GB18.Multi.grid_first
#print axioms GB18.Multi.grid_cross
#print axioms GB18.Multi.shift_cover
#print axioms GB18.Multi.unit_cut_totals
#print axioms GB18.Multi.vertical_heavy
#print axioms GB18.Multi.vertical_six

-- MixedTriple
#check GB18.Multi.triple_point
#check GB18.Multi.triple_lower
#check GB18.Multi.triple_polynomial
#check GB18.Multi.triple_arithmetic
#check GB18.Multi.ordered_hits
#check GB18.Multi.mixed_count
#check GB18.Multi.triple_exception
#check GB18.Multi.vertical_triple
#print axioms GB18.Multi.triple_point
#print axioms GB18.Multi.triple_lower
#print axioms GB18.Multi.triple_polynomial
#print axioms GB18.Multi.triple_arithmetic
#print axioms GB18.Multi.ordered_hits
#print axioms GB18.Multi.mixed_count
#print axioms GB18.Multi.triple_exception
#print axioms GB18.Multi.vertical_triple

-- FibreKernel
#check GB18.Mesh.e_add
#check GB18.Mesh.e_zero
#check GB18.Mesh.e_int
#check GB18.Mesh.e_nat
#check GB18.Mesh.e_conj
#check GB18.Mesh.e_mul_conj
#check GB18.Mesh.e_nat_mul
#check GB18.Mesh.e_one_iff
#check GB18.Mesh.D_geom
#check GB18.Mesh.D_int
#check GB18.Mesh.D_period
#check GB18.Mesh.D_grid
#check GB18.Mesh.C_nonneg
#check GB18.Mesh.C_upper
#check GB18.Mesh.D_cot
#print axioms GB18.Mesh.e_add
#print axioms GB18.Mesh.e_zero
#print axioms GB18.Mesh.e_int
#print axioms GB18.Mesh.e_nat
#print axioms GB18.Mesh.e_conj
#print axioms GB18.Mesh.e_mul_conj
#print axioms GB18.Mesh.e_nat_mul
#print axioms GB18.Mesh.e_one_iff
#print axioms GB18.Mesh.D_geom
#print axioms GB18.Mesh.D_int
#print axioms GB18.Mesh.D_period
#print axioms GB18.Mesh.D_grid
#print axioms GB18.Mesh.C_nonneg
#print axioms GB18.Mesh.C_upper
#print axioms GB18.Mesh.D_cot

-- FibreEnvelope
#check GB18.Mesh.amp_nonneg
#check GB18.Mesh.inner_cot
#check GB18.Mesh.C_cot
#check GB18.Mesh.C_edge
#check GB18.Mesh.trig_convex
#check GB18.Mesh.C_convex
#check GB18.Mesh.node_phase
#check GB18.Mesh.major_succ
#check GB18.Mesh.major_positive
#check GB18.Mesh.major_nonneg
#check GB18.Mesh.outside_edge
#check GB18.Mesh.outside_mid
#check GB18.Mesh.major_outside
#print axioms GB18.Mesh.amp_nonneg
#print axioms GB18.Mesh.inner_cot
#print axioms GB18.Mesh.C_cot
#print axioms GB18.Mesh.C_edge
#print axioms GB18.Mesh.trig_convex
#print axioms GB18.Mesh.C_convex
#print axioms GB18.Mesh.node_phase
#print axioms GB18.Mesh.major_succ
#print axioms GB18.Mesh.major_positive
#print axioms GB18.Mesh.major_nonneg
#print axioms GB18.Mesh.outside_edge
#print axioms GB18.Mesh.outside_mid
#print axioms GB18.Mesh.major_outside

-- FibreModes
#check GB18.Mesh.mode_zero
#check GB18.Mesh.mode_const
#check GB18.Mesh.mode_atom
#check GB18.Mesh.mode_D
#check GB18.Mesh.re_product
#check GB18.Mesh.mode_C
#check GB18.Mesh.mode_diag
#check GB18.Mesh.mode_step
#print axioms GB18.Mesh.mode_zero
#print axioms GB18.Mesh.mode_const
#print axioms GB18.Mesh.mode_atom
#print axioms GB18.Mesh.mode_D
#print axioms GB18.Mesh.re_product
#print axioms GB18.Mesh.mode_C
#print axioms GB18.Mesh.mode_diag
#print axioms GB18.Mesh.mode_step

-- FibreQuadrature
#check GB18.Mesh.loc_node
#check GB18.Mesh.node_step
#check GB18.Mesh.mode_mass
#check GB18.Mesh.mode_edge
#check GB18.Mesh.mode_major
#check GB18.Mesh.free_mesh
#check GB18.Mesh.major_cycle
#check GB18.Mesh.node_add
#check GB18.Mesh.major_add
#check GB18.Mesh.major_period
#check GB18.Mesh.mass_period
#check GB18.Mesh.major_interior
#check GB18.Mesh.major_continuous
#check GB18.Mesh.major_inside
#print axioms GB18.Mesh.loc_node
#print axioms GB18.Mesh.node_step
#print axioms GB18.Mesh.mode_mass
#print axioms GB18.Mesh.mode_edge
#print axioms GB18.Mesh.mode_major
#print axioms GB18.Mesh.free_mesh
#print axioms GB18.Mesh.major_cycle
#print axioms GB18.Mesh.node_add
#print axioms GB18.Mesh.major_add
#print axioms GB18.Mesh.major_period
#print axioms GB18.Mesh.mass_period
#print axioms GB18.Mesh.major_interior
#print axioms GB18.Mesh.major_continuous
#print axioms GB18.Mesh.major_inside

-- FibreProducts
#check GB18.Mesh.free3.first_two
#check GB18.Mesh.major_mean
#check GB18.Mesh.endpoint_mean
#check GB18.Mesh.exactMean.silent
#check GB18.Mesh.constant_zero
#check GB18.Mesh.free2.initial
#check GB18.Mesh.free2.next
#check GB18.Mesh.free3.last
#check GB18.Mesh.product_two
#check GB18.Mesh.product_three
#print axioms GB18.Mesh.free3.first_two
#print axioms GB18.Mesh.major_mean
#print axioms GB18.Mesh.endpoint_mean
#print axioms GB18.Mesh.exactMean.silent
#print axioms GB18.Mesh.constant_zero
#print axioms GB18.Mesh.free2.initial
#print axioms GB18.Mesh.free2.next
#print axioms GB18.Mesh.free3.last
#print axioms GB18.Mesh.product_two
#print axioms GB18.Mesh.product_three

-- FibreGrid
#check GB18.Mesh.upper_mean
#check GB18.Mesh.margin_mean
#check GB18.Mesh.upper_nonneg
#check GB18.Mesh.margin_nonneg
#check GB18.Mesh.shift_eq
#check GB18.Mesh.arc_lower
#check GB18.Mesh.arc_off
#check GB18.Mesh.arc_error
#check GB18.Mesh.signed_product
#check GB18.Mesh.lower_two_point
#check GB18.Mesh.sum_inter
#check GB18.Mesh.grid_pair_bound
#check GB18.Mesh.grid_triple_bound
#print axioms GB18.Mesh.upper_mean
#print axioms GB18.Mesh.margin_mean
#print axioms GB18.Mesh.upper_nonneg
#print axioms GB18.Mesh.margin_nonneg
#print axioms GB18.Mesh.shift_eq
#print axioms GB18.Mesh.arc_lower
#print axioms GB18.Mesh.arc_off
#print axioms GB18.Mesh.arc_error
#print axioms GB18.Mesh.signed_product
#print axioms GB18.Mesh.lower_two_point
#print axioms GB18.Mesh.sum_inter
#print axioms GB18.Mesh.grid_pair_bound
#print axioms GB18.Mesh.grid_triple_bound

-- FibreCriterion
#check GB18.Multi.square_pack
#check GB18.Multi.pair_floor
#check GB18.Multi.triple_cap
#check GB18.Multi.separated.large
#check GB18.Multi.separated.floor
#check GB18.Multi.separated_six
#check GB18.Multi.mixed_free_core
#print axioms GB18.Multi.square_pack
#print axioms GB18.Multi.pair_floor
#print axioms GB18.Multi.triple_cap
#print axioms GB18.Multi.separated.large
#print axioms GB18.Multi.separated.floor
#print axioms GB18.Multi.separated_six
#print axioms GB18.Multi.mixed_free_core

-- AxisWindow
#check GB18.Axis.general_major
#check GB18.Axis.window_upper
#check GB18.Axis.choose_window
#check GB18.Axis.clear_budget
#check GB18.Axis.fill_budget
#check GB18.Axis.transport
#print axioms GB18.Axis.general_major
#print axioms GB18.Axis.window_upper
#print axioms GB18.Axis.choose_window
#print axioms GB18.Axis.clear_budget
#print axioms GB18.Axis.fill_budget
#print axioms GB18.Axis.transport

-- AxisCore
#check GB18.Axis.clear_center
#check GB18.Axis.clear_window
#check GB18.Axis.folded_window
#check GB18.Axis.folded_core
#print axioms GB18.Axis.clear_center
#print axioms GB18.Axis.clear_window
#print axioms GB18.Axis.folded_window
#print axioms GB18.Axis.folded_core

-- ProductMask
#check GB18.Mesh.exactMean.sub
#check GB18.Mesh.exactMean.scale
#check GB18.Mesh.exactMean.one
#check GB18.Mesh.exactMean.weighted
#check GB18.Mesh.exactMean.total
#check GB18.Mesh.mask_mean
#check GB18.Mesh.loss_mean
#check GB18.Mesh.cap_mean
#check GB18.Mesh.major_center
#check GB18.Mesh.mask_bounds
#check GB18.Mesh.loss_nonneg
#check GB18.Mesh.cap_nonneg
#check GB18.Mesh.mask_hit
#check GB18.Mesh.cap_hit
#print axioms GB18.Mesh.exactMean.sub
#print axioms GB18.Mesh.exactMean.scale
#print axioms GB18.Mesh.exactMean.one
#print axioms GB18.Mesh.exactMean.weighted
#print axioms GB18.Mesh.exactMean.total
#print axioms GB18.Mesh.mask_mean
#print axioms GB18.Mesh.loss_mean
#print axioms GB18.Mesh.cap_mean
#print axioms GB18.Mesh.major_center
#print axioms GB18.Mesh.mask_bounds
#print axioms GB18.Mesh.loss_nonneg
#print axioms GB18.Mesh.cap_nonneg
#print axioms GB18.Mesh.mask_hit
#print axioms GB18.Mesh.cap_hit

-- ProductBand
#check GB18.Mesh.avoids.descend
#check GB18.Mesh.product_silent
#check GB18.Mesh.away.weighted
#check GB18.Mesh.prod_bounds
#check GB18.Mesh.prod_hit
#check GB18.Mesh.sum_weight
#print axioms GB18.Mesh.avoids.descend
#print axioms GB18.Mesh.product_silent
#print axioms GB18.Mesh.away.weighted
#print axioms GB18.Mesh.prod_bounds
#print axioms GB18.Mesh.prod_hit
#print axioms GB18.Mesh.sum_weight

-- ProductBound
#check GB18.Mesh.unit_free
#check GB18.Mesh.weight_lower
#check GB18.Mesh.weight_point
#check GB18.Mesh.weight_total
#check GB18.Mesh.product_obstruction
#print axioms GB18.Mesh.unit_free
#print axioms GB18.Mesh.weight_lower
#print axioms GB18.Mesh.weight_point
#print axioms GB18.Mesh.weight_total
#print axioms GB18.Mesh.product_obstruction

-- ProductCore
#check GB18.Multi.obstruction
#check GB18.Multi.product_budget
#check GB18.Multi.product_core
#check GB18.Multi.narrow_budget
#check GB18.Multi.narrow_core
#print axioms GB18.Multi.obstruction
#print axioms GB18.Multi.product_budget
#print axioms GB18.Multi.product_core
#print axioms GB18.Multi.narrow_budget
#print axioms GB18.Multi.narrow_core

-- SixObstruction
#check GB18.Multi.arc_multiple
#check GB18.Multi.all_phases_lower
#check GB18.Multi.concrete_six
#print axioms GB18.Multi.arc_multiple
#print axioms GB18.Multi.all_phases_lower
#print axioms GB18.Multi.concrete_six
