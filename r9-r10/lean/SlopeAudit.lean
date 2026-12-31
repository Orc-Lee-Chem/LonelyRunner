import SlopeAverage

/-! Audit the data of the signed depth certificate and both assembly entries.
The proof modules already print each explicit theorem's axioms. -/
namespace GB18.Multi

#check slopeStart
#print axioms slopeStart
#check SlopeMark
#print axioms SlopeMark
#check SlopeMark.mk
#print axioms SlopeMark.mk
#check SlopeMark.sol
#print axioms SlopeMark.sol
#check SlopeMark.det
#print axioms SlopeMark.det
#check SlopeMark.left
#print axioms SlopeMark.left
#check SlopeMark.right
#print axioms SlopeMark.right
#check SlopeMark.good
#print axioms SlopeMark.good
#check SlopeMark.lo
#print axioms SlopeMark.lo
#check SlopeMark.hi
#print axioms SlopeMark.hi
#check slope_short_edge
#print axioms slope_short_edge
#check slope_average_uncapped
#print axioms slope_average_uncapped

end GB18.Multi
