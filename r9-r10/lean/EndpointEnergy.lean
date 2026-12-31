import ProductMask
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The two endpoint Dirichlet values are linked by the sum of all the increments. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000

def gap (z w : ℂ) := (z.re-w.re)^2 + (z.im-w.im)^2

theorem sq_chain (x : ℕ → ℝ) (K : ℕ) :
    (x 0-x K)^2 ≤ K * ∑ j ∈ range K, (x j-x (j+1))^2 := by
  have he : ∑ j ∈ range K, (x j-x (j+1)) = x 0-x K := by
    induction K with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  have hh := sum_mul_sq_le_sq_mul_sq (range K) (fun _ => (1:ℝ)) (fun j => x j-x (j+1))
  simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,he] using hh

theorem gap_chain (z : ℕ → ℂ) (K : ℕ) :
    gap (z 0) (z K) ≤ K * ∑ j ∈ range K, gap (z j) (z (j+1)) := by
  simp only [gap,sum_add_distrib,mul_add]
  exact add_le_add (sq_chain (fun j => (z j).re) K) (sq_chain (fun j => (z j).im) K)

theorem gap_expand (M : ℕ) (x y : ℝ) :
    gap (D M x) (D M y) = C M x x + C M y y - 2*C M x y := by
  simp only [gap,C,mul_re,conj_re,conj_im]
  ring

theorem gap_cap (M : ℕ) (x y : ℝ) :
    gap (D M x) (D M y) ≤ 2*(C M x x + C M y y) := by
  simp only [gap,C,mul_re,conj_re,conj_im]
  linarith only [sq_nonneg ((D M x).re+(D M y).re),sq_nonneg ((D M x).im+(D M y).im)]

def chord (M K : ℕ) (x : ℝ) := gap (D M (node M x 0)) (D M (node M x K))

theorem chord_cap {K : ℕ} (hk : 2 ≤ K) (M : ℕ) (x : ℝ) :
    chord M K x ≤ K*(mass M x 0 + mass M x K) := by
  unfold chord mass
  have hh : (2:ℝ) ≤ K := by exact_mod_cast hk
  exact (gap_cap ..).trans (mul_le_mul_of_nonneg_right hh (add_nonneg (C_nonneg ..) (C_nonneg ..)))

theorem path_energy (M K : ℕ) (x : ℝ) :
    (∑ j ∈ range K, gap (D M (node M x j)) (D M (node M x (j+1)))) =
      2*major M K x - (mass M x 0+mass M x K) := by
  induction K with
  | zero => simp [major]; ring
  | succ k ih =>
    rw [sum_range_succ,ih,major_succ,gap_expand]
    unfold mass edge
    ring

theorem chord_lower (M K : ℕ) (x : ℝ) :
    chord M K x ≤ K*(2*major M K x - (mass M x 0+mass M x K)) := by
  rw [← path_energy]
  exact gap_chain (fun i => D M (node M x i)) K

end GB18.Mesh

