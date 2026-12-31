import Chord

/-! A rational certificate for forty-one samples, all arithmetic checked in Lean. -/
noncomputable section
namespace GB18.Band
open Finset
set_option maxHeartbeats 3500000

def score (j : ℕ) := lower |((j:ℝ)-10)/20| + lower |((j:ℝ)-30)/20|

theorem score_bound : (3432:ℝ)/100 ≤ ∑ j ∈ range 41, score j := by
  norm_num [Finset.sum_range_succ,score,lower,folded,min_def,abs_eq_max_neg,max_def]

end GB18.Band

