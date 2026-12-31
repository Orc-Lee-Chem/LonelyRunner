import LinearObstruction
import ChebyshevMask

/-! A quadratic with consecutive sign changes allowed only between integer nodes.
It equalizes the two endpoint costs in a linear majorant. -/
noncomputable section
namespace GB18.Blend
open Finset GB18.Mesh Polynomial
set_option maxHeartbeats 850000

def quadSlope (a k r : ℝ) := 1+(1-k)/a-r/k

def quad (a k r : ℝ) (n : ℕ) := ((n:ℝ)-k)*(k*n-a*r)/(a*k*r)

theorem quad_diff (a k r : ℝ) (n : ℕ) (hn : 2 < n) :
    diff (quad a k r) n 0 = 0 := by
  let P := (X-C k)*(C k*X-C (a*r))*C (a*k*r)⁻¹
  have hd : P.natDegree ≤ 2 := by
    unfold P
    apply le_trans natDegree_mul_le
    rw [natDegree_C,add_zero]
    apply le_trans natDegree_mul_le
    have hg : (X-C k).natDegree ≤ 1 := by apply le_trans (natDegree_sub_le ..); simp
    have hh : (C k*X-C (a*r)).natDegree ≤ 1 := by
      apply le_trans (natDegree_sub_le ..)
      apply max_le
      · apply le_trans natDegree_mul_le; simp
      · rw [natDegree_C]; omega
    exact Nat.add_le_add hg hh
  have he : quad a k r = fun n : ℕ => P.eval (n:ℝ) := by
    funext j
    simp [quad,P,div_eq_mul_inv]
  rw [he]
  exact diff_zero P n (hd.trans_lt hn)

theorem quad_test {a k : ℕ} {r : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)
    (hl : (k:ℝ)*(k-1:ℝ) ≤ a*r) (hu : a*r ≤ k*(k+1:ℝ)) :
    linearTest a 2 r (quadSlope a k r) 1 (quad a k r) := by
  have ha' : (0:ℝ) < a := by positivity
  have hk' : (0:ℝ) < k := by positivity
  refine ⟨?_,?_,quad_diff _ _ _⟩
  · unfold quad
    push_cast
    field_simp
    ring
  · intro n hn hn'
    constructor
    · apply div_nonneg _ (by positivity)
      rcases lt_trichotomy n k with h|h|h
      · have ht : (n:ℝ)+1 ≤ k := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by linarith only [hl,mul_le_mul_of_nonneg_left ht hk'.le])
      · simp [h]
      · have ht : (k:ℝ)+1 ≤ n := by exact_mod_cast h
        exact mul_nonneg (by linarith)
          (by linarith only [hu,mul_le_mul_of_nonneg_left ht hk'.le])
    · have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h₂ : (n:ℝ) ≤ a := by exact_mod_cast hn'
      have hg := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
      unfold quad quadSlope
      field_simp
      linarith only [mul_nonneg hk'.le hg]

theorem quad_integer {N a b k : ℕ} (hN : 20 ≤ N)
    (ha : 0<a) (hb : 0<b) (hk : 0<k)
    (hl : 20*N*k*k ≤ 41*a*b+20*N*k)
    (hu : 41*a*b ≤ 20*N*k*(k+1))
    (h : 41*(a+b)*N*k+40*N*k < 20*N^2*k+40*N*k^2+82*a*b) :
    let r : ℝ := b*(41/(20*N:ℝ))
    (∃ f, linearTest a 2 r (quadSlope a k r) 1 f) ∧
      (a:ℝ)/(20*N)+quadSlope a k r*a*(40/(20*N:ℝ))+r-1 < 0 := by
  have hn : (0:ℝ) < N := by positivity
  have ha' : (0:ℝ) < a := by positivity
  have hk' : (0:ℝ) < k := by positivity
  have hl' : 20*(N:ℝ)*k*k ≤ 41*a*b+20*N*k := by exact_mod_cast hl
  have hu' : 41*(a:ℝ)*b ≤ 20*N*k*(k+1) := by exact_mod_cast hu
  have h' : 41*((a:ℝ)+b)*N*k+40*N*k < 20*N^2*k+40*N*k^2+82*a*b := by exact_mod_cast h
  dsimp only
  constructor
  · exact ⟨_,quad_test ha hk (by positivity) (by field_simp; linarith only [hl'])
      (by field_simp; linarith only [hu'])⟩
  · unfold quadSlope
    field_simp
    linarith only [h']

end GB18.Blend

