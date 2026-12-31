import ForestCount

/-! The sufficient condition is independent of the prime. The coefficient
9600 covers the cost of a single endpoint for each unit velocity. -/
noncomputable section
namespace GB18.Forest
open Finset GB18.Mesh GB18.Label GB18.Multi Module
open scoped Classical
set_option maxHeartbeats 1350000

variable {ι : Type} [DecidableEq ι] {N p M k : ℕ} {U A B S : Finset ι} {v : ι → ℕ}


def budget (N m k : ℕ) : Prop :=
  5513680*(k-1)*(k-2)*(3*m-2*k)+7680000*N^2*m+9600*N*m <
    7296237*N*(k-1)*(2*m-k)+3840000*N^3

theorem charge_total {E : ι → Finset ℕ} {R : ι → Finset ι}
    (hs : ∀ y ∈ B, R y ⊆ A) (hR : ∀ y ∈ A, R y=A.erase y)
    (hh : ∀ j < p, 1 ≤ hits A E j+hits B E j) :
    3*(∑ j ∈ range p, edges A R E j)+6*(∑ j ∈ range p, edges B R E j)+6*p ≤
      6*(∑ j ∈ range p, (hits A E j + hits B E j)) +
      (∑ j ∈ range p, wedges A R E j)+3*(∑ j ∈ range p, wedges B R E j) := by
  have h := sum_le_sum (s:=range p) (fun j hj => charge hs hR j (hh j (mem_range.mp hj)))
  simpa only [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul,mul_comm p 6] using h

theorem excess_bound {R : ι → Finset ι} {s : ℝ} (hp : 0<p) (hN : 20 ≤ N)
    (hk : 3 ≤ A.card) (hp' : 400*N^2 ≤ p)
    (hs : ∀ y ∈ B, R y ⊆ A) (hR : ∀ y ∈ A, R y=A.erase y)
    (hC : ∀ y ∈ A ∪ B, (R y).card=A.card-1 ∧ cone p (20*N) v y (R y))
    (ht : N*(∑ j ∈ range p, (hits A (grid N p v s) j+hits B (grid N p v s) j)) ≤
          (A.card+B.card)*(2*p+N))
    (hh : ∀ j < p, 1 ≤ hits A (grid N p v s) j+hits B (grid N p v s) j) :
    ¬budget N (A.card+B.card) A.card := by
  have h := charge_total hs hR hh
  have ca := fun y (hy : y ∈ A) => hC y (mem_union_left _ hy)
  have cb := fun y (hy : y ∈ B) => hC y (mem_union_right _ hy)
  have e₁ := edge_sum hN hp hk ca s
  have e₂ := edge_sum hN hp hk cb s
  have w₁ := wedge_sum hN hp hk ca s
  have w₂ := wedge_sum hN hp hk cb s
  unfold budget
  rw [show 2*(A.card+B.card)-A.card=A.card+2*B.card by omega,
    show 3*(A.card+B.card)-2*A.card=A.card+3*B.card by omega]
  intro hu
  linarith only [Nat.mul_lt_mul_of_pos_right hu hp,
    Nat.mul_le_mul_left (640000*N^3) h,Nat.mul_le_mul_left (3840000*N^2) ht,
    Nat.mul_le_mul_left ((A.card+B.card)*N) hp',
    Nat.mul_le_mul_left N e₁,Nat.mul_le_mul_left N e₂,w₁,w₂]

end GB18.Forest
