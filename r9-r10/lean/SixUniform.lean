import SixPolynomial

/-! Uniform bounds, including the gain from simultaneous rounding of m
and of the side threshold. No calculus, interval subdivision or lookup
tables are needed. -/
noncomputable section
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1800000

def balancedNumerator (n : ℝ) :=
  32079/640000*n^2 + 6034311/512000*n + 97

def relaxedNumerator (n : ℝ) :=
  979187/673920000*n^2 + 114538129/19712160*n + 68

variable {n a b : ℝ}

theorem balanced_poly (hn : 20 ≤ n)
    (h : ((a+b ≤ (3*n-2)/5) ∧ n/5 ≤ a ∧ n/5 ≤ b) ∨
      ((a+b ≤ (3*n-1)/5) ∧ (n+3)/5 ≤ a ∧ (n+3)/5 ≤ b)) :
    polyTest n (a+b) (a*b) (balancedNumerator n) := by
  have h₁ : 0 ≤ n := by linarith
  have h₂ : 20*n ≤ n^2 := by linarith only [mul_le_mul_of_nonneg_left hn h₁]
  have h₃ : 20*n^2 ≤ n^3 := by linarith only [mul_le_mul_of_nonneg_left h₂ h₁]
  unfold balancedNumerator
  rcases h with ⟨hm,ha,hb⟩|⟨hm,ha,hb⟩ <;>
    apply poly_of_sides hm rfl ha hb
  all_goals
    try unfold polyTest
    linarith only [h₁,h₂,h₃,hn]

theorem relaxed_poly (hn : 20 ≤ n)
    (h : ((a+b ≤ (3*n-2)/5) ∧ 39*n/200 ≤ a ∧ 39*n/200 ≤ b) ∨
      ((a+b ≤ (3*n-1)/5) ∧ (39*n+2)/200 ≤ a ∧ (39*n+2)/200 ≤ b)) :
    polyTest n (a+b) (a*b) (relaxedNumerator n) := by
  have h₁ : 0 ≤ n := by linarith
  have h₂ : 20*n ≤ n^2 := by linarith only [mul_le_mul_of_nonneg_left hn h₁]
  have h₃ : 20*n^2 ≤ n^3 := by linarith only [mul_le_mul_of_nonneg_left h₂ h₁]
  unfold relaxedNumerator
  rcases h with ⟨hm,ha,hb⟩|⟨hm,ha,hb⟩ <;>
    apply poly_of_sides hm rfl ha hb
  all_goals
    try unfold polyTest
    linarith only [h₁,h₂,h₃,hn]

variable {N x y : ℕ}

theorem balanced_integer_poly (hN : 20 ≤ N) (hm : x+y=N-1-2*N/5)
    (hx : N ≤ 5*x) (hy : N ≤ 5*y) :
    polyTest N ((x:ℝ)+y) ((x:ℝ)*y) (balancedNumerator N) := by
  apply balanced_poly (by exact_mod_cast hN)
  by_cases he : 5*(x+y)+2 ≤ 3*N
  · left
    have hm' : 5*((x:ℝ)+y)+2 ≤ 3*N := by exact_mod_cast he
    have hx' : (N:ℝ) ≤ 5*x := by exact_mod_cast hx
    have hy' : (N:ℝ) ≤ 5*y := by exact_mod_cast hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · right
    have hm' : 5*((x:ℝ)+y)+1 ≤ 3*N := by
      exact_mod_cast (show 5*(x+y)+1 ≤ 3*N by omega)
    have hx' : (N:ℝ)+3 ≤ 5*x := by exact_mod_cast (show N+3 ≤ 5*x by omega)
    have hy' : (N:ℝ)+3 ≤ 5*y := by exact_mod_cast (show N+3 ≤ 5*y by omega)
    exact ⟨by linarith,by linarith,by linarith⟩

theorem relaxed_integer_poly (hN : 20 ≤ N) (hm : x+y=N-1-2*N/5)
    (hx : 39*N ≤ 200*x) (hy : 39*N ≤ 200*y) :
    polyTest N ((x:ℝ)+y) ((x:ℝ)*y) (relaxedNumerator N) := by
  apply relaxed_poly (by exact_mod_cast hN)
  by_cases he : 5*(x+y)+2 ≤ 3*N
  · left
    have hm' : 5*((x:ℝ)+y)+2 ≤ 3*N := by exact_mod_cast he
    have hx' : 39*(N:ℝ) ≤ 200*x := by exact_mod_cast hx
    have hy' : 39*(N:ℝ) ≤ 200*y := by exact_mod_cast hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · right
    have hm' : 5*((x:ℝ)+y)+1 ≤ 3*N := by
      exact_mod_cast (show 5*(x+y)+1 ≤ 3*N by omega)
    have hx' : 39*(N:ℝ)+2 ≤ 200*x := by exact_mod_cast (show 39*N+2 ≤ 200*x by omega)
    have hy' : 39*(N:ℝ)+2 ≤ 200*y := by exact_mod_cast (show 39*N+2 ≤ 200*y by omega)
    exact ⟨by linarith,by linarith,by linarith⟩

variable {p : ℕ} {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))}

theorem vertical_balanced_uniform (hN : 20 ≤ N) (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : N ≤ 5*A.card) (hb : N ≤ 5*B.card)
    (hz : safePhase N p v s) (h : separated p v A B) (hf : ¬ lonely N v) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    (32079/640000*(N:ℝ)^2+6034311/512000*N+97)*p < (N:ℝ)^4*H.card ∧
    H ⊆ six p (hits A E) (hits B E) := by
  have hm' := (unit_cut_totals hN hp hm hU hd s).1
  exact vertical_poly hN hp hU (by omega) (by omega) hz h hf
    (balanced_integer_poly hN hm' ha hb)

theorem vertical_relaxed_uniform (hN : 20 ≤ N) (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 39*N ≤ 200*A.card) (hb : 39*N ≤ 200*B.card)
    (hz : safePhase N p v s) (h : separated p v A B) (hf : ¬ lonely N v) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    (979187/673920000*(N:ℝ)^2+114538129/19712160*N+68)*p < (N:ℝ)^4*H.card ∧
    H ⊆ six p (hits A E) (hits B E) := by
  have hm' := (unit_cut_totals hN hp hm hU hd s).1
  exact vertical_poly hN hp hU (by omega) (by omega) hz h hf
    (relaxed_integer_poly hN hm' ha hb)

end GB18.Multi
