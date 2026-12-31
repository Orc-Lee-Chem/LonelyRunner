import AngleGate
import UniformCore
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


open PrimeBlockTools Multi
variable {N p : ℕ}

theorem range_check (hN : 20 ≤ N)
    (hr : N≤41 ∨ N=43 ∨ N=44 ∨ N=45 ∨ N=46 ∨ N=48 ∨ N=50)
    {m : ℕ} (hm : m=N-1-2*N/5) :
    (41*(m:ℝ)-20*N)^2 < 36.99^2*(m:ℝ) := by
  have h : 10000*(41*(m:ℤ)-20*N)^2 < 13682601*(m:ℤ) := by
    subst m
    have he : N ≤ 50 := by omega
    interval_cases N <;> first | decide +kernel | omega
  have h' : 10000*(41*(m:ℝ)-20*N)^2 < 13682601*(m:ℝ) := by exact_mod_cast h
  linarith only [h']

theorem full_range (hN : 20 ≤ N)
    (hr : N≤41 ∨ N=43 ∨ N=44 ∨ N=45 ∨ N=46 ∨ N=48 ∨ N=50)
    (hp : p.Prime) (hbig : (20*N)^2 ≤ p)
    (v : Fin (N-1) → ℕ) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (a : Fin (N-1) → ℤ)
    (ht : test p (20*N) (units p v) (units p v) v a) :
    lonely N v :=
  signed_gate hN hp hbig v hv hm (units p v) a ht (range_check hN hr (units_card hN hm))


#check range_check
#print axioms range_check
#check full_range
#print axioms full_range
end GB18.AngleGram
