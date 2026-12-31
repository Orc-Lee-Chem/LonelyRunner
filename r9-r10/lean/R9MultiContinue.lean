import R9MultiQuadratic
import EndpointEnergy
import EndpointMean
import EndpointFloor
import TwoInOneOut
import SingletonSurplus
import SingletonFifty

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- EndpointEnergy
#check GB18.Mesh.sq_chain
#check GB18.Mesh.gap_chain
#check GB18.Mesh.gap_expand
#check GB18.Mesh.gap_cap
#check GB18.Mesh.chord_cap
#check GB18.Mesh.path_energy
#check GB18.Mesh.chord_lower
#print axioms GB18.Mesh.sq_chain
#print axioms GB18.Mesh.gap_chain
#print axioms GB18.Mesh.gap_expand
#print axioms GB18.Mesh.gap_cap
#print axioms GB18.Mesh.chord_cap
#print axioms GB18.Mesh.path_energy
#print axioms GB18.Mesh.chord_lower

-- EndpointMean
#check GB18.Mesh.corrected_nonneg
#check GB18.Mesh.corrected_below
#check GB18.Mesh.cross_mean
#check GB18.Mesh.corrected_mean
#check GB18.Mesh.below_mean
#print axioms GB18.Mesh.corrected_nonneg
#print axioms GB18.Mesh.corrected_below
#print axioms GB18.Mesh.cross_mean
#print axioms GB18.Mesh.corrected_mean
#print axioms GB18.Mesh.below_mean

-- EndpointFloor
#check GB18.Mesh.corrected_point
#check GB18.Mesh.corrected_pair_bound
#check GB18.Mesh.improved_floor
#print axioms GB18.Mesh.corrected_point
#print axioms GB18.Mesh.corrected_pair_bound
#print axioms GB18.Mesh.improved_floor

-- TwoInOneOut
#check GB18.Mesh.outside_point
#check GB18.Mesh.fifty_outside
#print axioms GB18.Mesh.outside_point
#print axioms GB18.Mesh.fifty_outside

-- SingletonSurplus
#check GB18.Multi.outside_excess
#check GB18.Multi.outside_limit
#print axioms GB18.Multi.outside_excess
#print axioms GB18.Multi.outside_limit

-- SingletonFifty
#check GB18.Multi.singleton_fifty
#check GB18.Multi.lone_column_pair
#check GB18.Multi.lone_column_triple
#check GB18.Multi.rank_two_short
#print axioms GB18.Multi.singleton_fifty
#print axioms GB18.Multi.lone_column_pair
#print axioms GB18.Multi.lone_column_triple
#print axioms GB18.Multi.rank_two_short
