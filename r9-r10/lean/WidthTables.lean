import VariableSchedule

/- Rational schedules only. Every inequality is proved by norm_num. -/
noncomputable section
namespace GB18.Ratio
set_option maxHeartbeats 2800000

theorem eleven1831 : Schedule (1831/1000) (1/20) (2509/5000) 5 := by
  apply five_steps (A := 7739/10000) (B := 467/625) (C := 281/400) (D := 251/400)
  all_goals first | (constructor <;> norm_num <;> done) | norm_num

#check eleven1831
#print axioms eleven1831

theorem eleven18308 : Schedule (4577097044689/2500000000000) (1/20) (2500000000005189/5000000000000000) 5 := by
  apply five_steps (A := 38693873402201/50000000000000) (B := 1867518322366697/2500000000000000) (C := 7019733684320333/10000000000000000) (D := 6264971086222981/10000000000000000)
  all_goals first | (constructor <;> norm_num <;> done) | norm_num

#check eleven18308
#print axioms eleven18308

theorem eleven116 : Schedule (11/6) (51/1000) (5097/10000) 5 := by
  apply five_steps (A := 7721/10000) (B := 1493/2000) (C := 1407/2000) (D := 789/1250)
  all_goals first | (constructor <;> norm_num <;> done) | norm_num

#check eleven116
#print axioms eleven116

end GB18.Ratio
