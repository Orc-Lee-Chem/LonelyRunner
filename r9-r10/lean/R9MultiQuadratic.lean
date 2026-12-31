import R9MultiFar
import LinearBlend
import LinearObstruction
import LinearQuadratic
import LinearVelocity
import ForestGain
import ForestCore
import RankTwo
import BalancedQuad
import QuadThreshold
import QuadCore
import QuadTable

/-! Audit of the new modules. The earlier ones are checked separately. -/
set_option pp.universes false
set_option pp.proofs false
set_option format.width 280

-- LinearBlend
#check GB18.Blend.lift_linear
#check GB18.Blend.lift_budget
#print axioms GB18.Blend.lift_linear
#print axioms GB18.Blend.lift_budget

-- LinearObstruction
#check GB18.Blend.linear_total
#print axioms GB18.Blend.linear_total

-- LinearQuadratic
#check GB18.Blend.parabola_degree
#check GB18.Blend.parabola_cases
#print axioms GB18.Blend.parabola_degree
#print axioms GB18.Blend.parabola_cases

-- LinearVelocity
#check GB18.Multi.twenty_linear
#check GB18.Multi.twenty_all_cuts
#print axioms GB18.Multi.twenty_linear
#print axioms GB18.Multi.twenty_all_cuts

-- ForestGain
#check GB18.Blend.forest_point
#check GB18.Blend.forest_total
#print axioms GB18.Blend.forest_point
#print axioms GB18.Blend.forest_total

-- ForestCore
#check GB18.Multi.twenty_forest
#print axioms GB18.Multi.twenty_forest

-- RankTwo
#check GB18.Multi.singleton_free
#check GB18.Multi.rank_two_reduction
#check GB18.Multi.rank_two_core
#print axioms GB18.Multi.singleton_free
#print axioms GB18.Multi.rank_two_reduction
#print axioms GB18.Multi.rank_two_core

-- BalancedQuad
#check GB18.Blend.quad_diff
#check GB18.Blend.quad_test
#check GB18.Blend.quad_integer
#print axioms GB18.Blend.quad_diff
#print axioms GB18.Blend.quad_test
#print axioms GB18.Blend.quad_integer

-- QuadThreshold
#check GB18.Blend.quad_bracket
#check GB18.Blend.threshold_all
#check GB18.Blend.threshold_test
#print axioms GB18.Blend.quad_bracket
#print axioms GB18.Blend.threshold_all
#print axioms GB18.Blend.threshold_test

-- QuadCore
#check GB18.Multi.quad_core
#check GB18.Multi.quad_corank_core
#print axioms GB18.Multi.quad_core
#print axioms GB18.Multi.quad_corank_core

-- QuadTable
#check GB18.Multi.short_table_test
#check GB18.Multi.short_table_core
#print axioms GB18.Multi.short_table_test
#print axioms GB18.Multi.short_table_core
