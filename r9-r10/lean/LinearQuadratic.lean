import LinearBlend
import ChebyshevMask

/-! Quadratic certificates on the large sides 7, 8, 9 and 10. -/
noncomputable section
namespace GB18.Blend
open Finset GB18.Mesh Polynomial
set_option maxHeartbeats 850000

def parabola (k : ℝ) (n : ℕ) := ((n:ℝ)-k)*(n-(k+1))/(k*(k+1))

theorem parabola_degree (k : ℝ) (n : ℕ) (hn : 2 < n) :
    diff (parabola k) n 0 = 0 := by
  let P := (X-C k)*(X-C (k+1))*C (k*(k+1))⁻¹
  have hd : P.natDegree ≤ 2 := by
    unfold P
    apply le_trans natDegree_mul_le
    rw [natDegree_C,add_zero]
    apply le_trans natDegree_mul_le
    have hg (x : ℝ) : (X-C x).natDegree ≤ 1 := by
      apply le_trans (natDegree_sub_le ..)
      simp
    exact Nat.add_le_add (hg k) (hg (k+1))
  have he : parabola k = fun n : ℕ => P.eval (n:ℝ) := by
    funext j
    simp [parabola,P,div_eq_mul_inv]
  rw [he]
  exact diff_zero P n (hd.trans_lt hn)

theorem parabola_cases {a : ℕ} {r c β : ℝ}
    (h : (a=7 ∧ r=164/400 ∧ c=73/100 ∧ β=1) ∨ (a=8 ∧ r=123/400 ∧ c=80/100 ∧ β=1) ∨
      (a=9 ∧ r=82/400 ∧ c=80/100 ∧ β=1) ∨
      (a=10 ∧ r=41/400 ∧ c=164/400 ∧ β=205/400)) :
    ∃ f, linearTest a 2 r c β f := by
  have ha : a ≤ 10 := by rcases h with h|h|h|h <;> omega
  have aux (n : ℕ) (hn : 0 < n) (hn' : n ≤ a) :
      n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨parabola 2,by norm_num [parabola],?_,parabola_degree _⟩
    intro n hn hn'
    rcases aux n hn hn' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at hn' <;> norm_num [parabola]
  · refine ⟨parabola 2,by norm_num [parabola],?_,parabola_degree _⟩
    intro n hn hn'
    rcases aux n hn hn' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at hn' <;> norm_num [parabola]
  · refine ⟨parabola 1,by norm_num [parabola],?_,parabola_degree _⟩
    intro n hn hn'
    rcases aux n hn hn' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at hn' <;> norm_num [parabola]
  · refine ⟨parabola 1,by norm_num [parabola],?_,parabola_degree _⟩
    intro n hn hn'
    rcases aux n hn hn' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at hn' <;> norm_num [parabola]

end GB18.Blend

