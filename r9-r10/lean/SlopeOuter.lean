import JointBound

/-! Outer two strips, with inner endpoints excluded. -/
noncomputable section
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical

def outer (p : ℕ) (s : ℝ) (u : ℕ) : Finset ℕ :=
  (range p).filter (fun j => ∃ k : ℤ,
    1/20 < |(u:ℝ)*((j+s)/p)-k| ∧ |(u:ℝ)*((j+s)/p)-k| ≤ 3/50)

#check outer
#print axioms outer

end GB18.Multi
