import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A local counting consequence of cross-cut overlaps. All counts retain multiplicities.
The bound counts only the shifts with positive defect. -/
namespace GB18.Multi
open Finset
set_option maxHeartbeats 800000

theorem positive_part (x y : ℕ) (h : 1 ≤ x+y) :
    x*y+1 ≤ x+y+(x-1)*(y-1) ∧
    (x-1)*(y-1) ≤ x.choose 2 * y.choose 2 := by
  have aux (n : ℕ) : n-1 ≤ n.choose 2 := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      omega
  refine ⟨?_,Nat.mul_le_mul (aux _) (aux _)⟩
  cases x <;> cases y <;> simp_all
  nlinarith

/-- Count a strict subset of the sixfold-or-higher shifts when possible. -/
def defect (x y : ℕ) := 2*x*y+3-3*(x+y)

theorem defect_support {x y : ℕ} (h : 1 ≤ x+y) (hd : 0 < defect x y) :
    2 ≤ x ∧ 2 ≤ y ∧ 6 ≤ x+y := by
  unfold defect at hd
  have hx : 2 ≤ x := by
    by_contra! h'
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> simp_all
    omega
  have hy : 2 ≤ y := by
    by_contra! h'
    rcases (show y=0 ∨ y=1 by omega) with rfl|rfl <;> simp_all
    omega
  refine ⟨hx,hy,?_⟩
  by_contra! h'
  rcases (show x=2 ∨ x=3 by omega) with rfl|rfl <;> omega

theorem defect_cap {x y a b : ℕ} (hx : x ≤ a) (hy : y ≤ b) (h : 1 ≤ x+y) :
    defect x y ≤ defect a b := by
  by_cases hd : 0 < defect x y
  · obtain ⟨h₁,h₂,_⟩ := defect_support h hd
    have hu : 2*x*y+3*(a+b) ≤ 2*a*b+3*(x+y) := by
      nlinarith only [hx, hy, show 2*a + x*y ≤ a*y + 2*x by nlinarith,
        show 2*b + y*a ≤ b*a + 2*y by nlinarith]
    unfold defect at *
    omega
  · omega

theorem six_point {x y a b : ℕ} (hx : x ≤ a) (hy : y ≤ b) (h : 1 ≤ x+y) :
    2*x*y+3 ≤ 3*(x+y) + 2*a*b*(if 6 ≤ x+y then 1 else 0) := by
  split
  · rw [mul_one]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hy
    omega
  · have : ¬ 0 < defect x y := fun hd => by exact ‹¬6 ≤ x+y› (defect_support h hd).2.2
    unfold defect at this
    omega

def heavy (p : ℕ) (X Y : ℕ → ℕ) :=
  (range p).filter (fun j => 0 < defect (X j) (Y j))

def six (p : ℕ) (X Y : ℕ → ℕ) :=
  (range p).filter (fun j => 6 ≤ X j + Y j)

theorem heavy_subset {p : ℕ} {X Y : ℕ → ℕ} (hc : ∀ j < p, 1 ≤ X j + Y j) :
    heavy p X Y ⊆ six p X Y := by
  intro j hj
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,(defect_support (hc _ (mem_range.mp hj)) hd).2.2⟩

theorem sum_cap {p a b : ℕ} {X Y : ℕ → ℕ}
    (hx : ∀ j < p, X j ≤ a) (hy : ∀ j < p, Y j ≤ b)
    (hc : ∀ j < p, 1 ≤ X j + Y j) :
    2*(∑ j ∈ range p, X j * Y j) + 3*p ≤
      3*(∑ j ∈ range p, (X j + Y j)) + defect a b * (heavy p X Y).card := by
  have hp := sum_le_sum (s:=range p)
    (f:=fun j => 2*(X j*Y j)+3)
    (g:=fun j => 3*(X j+Y j)+(if 0 < defect (X j) (Y j) then defect a b else 0))
    (by
      intro j hj
      have hm := mem_range.mp hj
      have := defect_cap (hx j hm) (hy j hm) (hc j hm)
      rw [← mul_assoc]
      split <;> unfold defect at * <;> omega)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at hp
  simpa only [heavy,Nat.cast_id,mul_comm] using hp

/-- Necessary bound valid also on unbalanced cuts, with no division by a potentially zero cap. -/
theorem sharp_bound {N p a b : ℕ} {X Y : ℕ → ℕ}
    (hx : ∀ j < p, X j ≤ a) (hy : ∀ j < p, Y j ≤ b)
    (hc : ∀ j < p, 1 ≤ X j + Y j)
    (hs : N * (∑ j ∈ range p, (X j + Y j)) ≤ (a+b)*(2*p+N))
    (ht : 19*a*b*p ≤ 5*N^2*(∑ j ∈ range p, X j * Y j)) :
    38*a*b*p+15*N^2*p ≤ 15*N*(a+b)*(2*p+N)+5*N^2*defect a b*(heavy p X Y).card := by
  linarith only [ht,Nat.mul_le_mul_left (15*N) hs,
    Nat.mul_le_mul_left (5*N^2) (sum_cap hx hy hc)]

theorem balanced_arithmetic {N p a b H : ℕ}
    (hp : 2*N^2 < p) (hm : 5*(a+b) < 3*N) (ha : N ≤ 5*a) (hb : N ≤ 5*b)
    (hu : 38*a*b*p+15*N^2*p ≤ 15*N*(a+b)*(2*p+N)+5*N^2*defect a b*H) :
    p < 20*N^2*H := by
  have hN : 0 < N := by omega
  have hab : 5*N*(a+b) ≤ 25*a*b+N^2 := by nlinarith
  have hd : defect a b ≤ 2*a*b := by unfold defect; omega
  have hs : 30*N*(a+b) < 9*p := by nlinarith only [Nat.mul_lt_mul_of_pos_left hm hN, hp]
  by_contra! h
  have hm' : 10*N^2*defect a b*H ≤ a*b*p := by
    linarith only [Nat.mul_le_mul_left (a*b) h, Nat.mul_le_mul_right (10*N^2*H) hd]
  have hq : 75*a*b*p+30*N^2*p ≤ 60*N*(a+b)*p+30*N^2*(a+b) := by
    linarith only [hu, hm']
  have hr : 9*N*p ≤ 30*N^2*(a+b) := by
    linarith only [hq, Nat.mul_le_mul_right (3*p) hab,
      Nat.mul_le_mul_left (9*N*p) (show 5*(a+b)+1 ≤ 3*N by omega)]
  linarith only [hr,Nat.mul_lt_mul_of_pos_left hs hN]

theorem many_heavy {N p a b : ℕ} {X Y : ℕ → ℕ}
    (hp : 400*N^2 < p)
    (hm : 5*(a+b) < 3*N) (ha : N ≤ 5*a) (hb : N ≤ 5*b)
    (hx : ∀ j < p, X j ≤ a) (hy : ∀ j < p, Y j ≤ b)
    (hc : ∀ j < p, 1 ≤ X j + Y j)
    (hs : N * (∑ j ∈ range p, (X j + Y j)) ≤ (a+b)*(2*p+N))
    (ht : 19*a*b*p ≤ 5*N^2*(∑ j ∈ range p, X j * Y j)) :
    p < 20*N^2*(heavy p X Y).card ∧ 21 ≤ (heavy p X Y).card := by
  have h := balanced_arithmetic (show 2*N^2 < p by omega) hm ha hb (sharp_bound hx hy hc hs ht)
  refine ⟨h,?_⟩
  by_contra! h'
  linarith only [hp,h,Nat.mul_le_mul_left (20*N^2) (show (heavy p X Y).card ≤ 20 by omega)]

theorem many_six {N p a b : ℕ} {X Y : ℕ → ℕ}
    (hN : 20 ≤ N) (hp : 400*N^2 < p)
    (hm : a+b = N-1-2*N/5) (ha : N ≤ 5*a) (hb : N ≤ 5*b)
    (hx : ∀ j < p, X j ≤ a) (hy : ∀ j < p, Y j ≤ b)
    (hc : ∀ j < p, 1 ≤ X j + Y j)
    (hs : N * (∑ j ∈ range p, (X j + Y j)) ≤ (a+b)*(2*p+N))
    (ht : 19*a*b*p ≤ 5*N^2*(∑ j ∈ range p, X j * Y j)) :
    p < 20*N^2*(six p X Y).card ∧ 21 ≤ (six p X Y).card := by
  obtain ⟨h₁,h₂⟩ := many_heavy hp (by omega) ha hb hx hy hc hs ht
  have hm' := card_le_card (heavy_subset hc)
  exact ⟨h₁.trans_le (Nat.mul_le_mul_left _ hm'), h₂.trans hm'⟩

end GB18.Multi
