import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Finite interpolation on a cyclic mesh. No limit in the mesh size is needed. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped Real ComplexConjugate
set_option maxHeartbeats 1200000

def e (x : ℝ) : ℂ := Complex.exp (x * (2 * π * I))

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,ofReal_add,add_mul,Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_int (k : ℤ) : e (k:ℝ) = 1 := by
  simp only [e,ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]

theorem e_nat (k : ℕ) : e (k:ℝ) = 1 := by
  simp only [e,ofReal_natCast,Complex.exp_nat_mul_two_pi_mul_I]

theorem e_conj (x : ℝ) : conj (e x) = e (-x) := by
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  simp [e, ← Complex.exp_conj,h2]

theorem e_mul_conj (x y : ℝ) : e x * conj (e y) = e (x-y) := by
  rw [e_conj, ← e_add, sub_eq_add_neg]

theorem e_nat_mul (k : ℕ) (x : ℝ) : e (k*x) = e x ^ k := by
  simp only [e,ofReal_mul,ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

theorem e_one_iff {x : ℝ} : e x = 1 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    have hn : (2*(π:ℂ)*I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have := mul_right_cancel₀ hn hk
    exact ⟨k,by exact_mod_cast this⟩
  · rintro ⟨k,rfl⟩
    exact e_int k

def D (M : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range M, e (k*x)

theorem D_geom (M : ℕ) (x : ℝ) :
    D M x * (e x - 1) = e (M*x)-1 := by
  unfold D
  simp only [e_nat_mul]
  exact geom_sum_mul _ _

theorem D_int (M : ℕ) (k : ℤ) : D M (k:ℝ) = M := by
  simp [D,e_nat_mul,e_int]

theorem D_period (M : ℕ) (x : ℝ) (k : ℤ) :
    D M (x+k) = D M x := by simp [D,e_nat_mul,e_add,e_int]

theorem D_grid {M : ℕ} (hm : 0 < M) (k : ℤ) :
    D M (k/M) = if (M:ℤ) ∣ k then M else 0 := by
  have hn : (M:ℝ) ≠ 0 := by positivity
  split
  · rename_i h
    obtain ⟨u,hu⟩ := h
    rw [hu,show (((M:ℤ)*u:ℤ):ℝ)/(M:ℝ) = u by push_cast; field_simp]
    exact D_int _ _
  · rename_i h
    have hne : e (k/M) ≠ 1 := by
      intro he
      obtain ⟨u,hu⟩ := e_one_iff.mp he
      apply h
      refine ⟨u,?_⟩
      have hh := (div_eq_iff hn).mp hu
      rw [mul_comm] at hh
      exact_mod_cast hh
    have hg := D_geom M (k/M)
    rw [show (M:ℝ)*(k/M) = (k:ℝ) by field_simp, e_int, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)

def C (M : ℕ) (x y : ℝ) : ℝ := (D M x * conj (D M y)).re

theorem C_nonneg (M : ℕ) (x : ℝ) : 0 ≤ C M x x := by
  simp only [C, mul_re, conj_re, conj_im]
  nlinarith only [sq_nonneg (D M x).re,sq_nonneg (D M x).im]

theorem C_upper (M : ℕ) (x y : ℝ) :
    2 * C M x y ≤ C M x x + C M y y := by
  simp only [C, mul_re, conj_re, conj_im]
  nlinarith only [sq_nonneg ((D M x).re-(D M y).re),sq_nonneg ((D M x).im-(D M y).im)]

theorem D_cot {M : ℕ} {x : ℝ} (h : 0 < x) (h' : x < 1) :
    D M x = (1-e (M*x))/2 * (1+ (Real.cos (π*x)/Real.sin (π*x) : ℝ)*I) := by
  have hs : 0 < Real.sin (π*x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs' : ((Real.sin (π*x):ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hex : e x = (Real.cos (π*x)+Real.sin (π*x)*I:ℂ)^2 := by
    rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_nat_mul]
    unfold e
    push_cast
    ring_nf
  have hne : e x ≠ 1 := by
    intro he
    obtain ⟨k,hk⟩ := e_one_iff.mp he
    rw [hk] at h h'
    have h₁ : 0 < k := by exact_mod_cast h
    have h₂ : k < 1 := by exact_mod_cast h'
    omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [D_geom, mul_assoc]
  have hid : (1+ (Real.cos (π*x)/Real.sin (π*x) : ℝ)*I) * (e x - 1) = -2 := by
    rw [hex, ofReal_div]
    have ht : (Real.cos (π*x):ℂ)^2 + (Real.sin (π*x):ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq _
    have hi : I^2 = -1 := I_sq
    field_simp
    linear_combination
      ((Real.cos (π*x):ℂ) * I - Real.sin (π*x)) * ht +
      ((Real.sin (π*x):ℂ)^3 + 2 * Real.cos (π*x)^2 * Real.sin (π*x)
       + Real.cos (π*x)*Real.sin (π*x)^2*I) * hi
  rw [hid]
  ring

end GB18.Mesh
