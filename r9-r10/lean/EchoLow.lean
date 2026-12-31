import EchoMode
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace GB18.Harmonic
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1600000
variable {N p M K H : ℕ}

open Complex
open scoped Real ComplexConjugate

theorem low_values (x : ℝ) :
    mass 1 x 0 = 1 ∧ mass 2 x 0 = 2+2*(e x).re ∧ mass 3 x 0 = (1+2*(e x).re)^2 := by
  have h : (e x).re^2+(e x).im^2=1 := by
    have h := congrArg Complex.re (e_mul_conj x x)
    rw [sub_self,e_zero,Complex.one_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h
    linarith
  have h₂ : D 2 x = 1+e x := by simp [D,sum_range_succ,e_zero]
  have h₃ : D 3 x = 1+e x+e x*e x := by
    change D (2+1) x = _
    rw [show D (2+1) x = D 2 x + e ((2:ℕ)*x) from sum_range_succ _ _,h₂,e_nat_mul,pow_two]
  simp only [mass,node,Nat.cast_zero,zero_div,sub_zero,C,h₂,h₃]
  refine ⟨by simp [D,e_zero],?_,?_⟩
  · simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,
      Complex.add_im,Complex.one_re,Complex.one_im]
    linarith only [h]
  · simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,
      Complex.add_im,Complex.one_re,Complex.one_im]
    linear_combination ((e x).re^2+(e x).im^2+2*(e x).re)*h

theorem low_cos {x : ℝ} (hN : 20≤N) (hx : |x| ≤ 1/(N:ℝ)) : 9/10 ≤ (e x).re := by
  have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hy : |x| ≤ 1/20 := hx.trans (one_div_le_one_div_of_le (by norm_num) hn)
  have hb : |x*(2*π)| ≤ 2/5 := by
    rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
    have hle : 2*π ≤ 8 := by linarith [Real.pi_lt_four]
    exact (mul_le_mul hy hle (by positivity) (by norm_num)).trans (by norm_num)
  have he : (e x).re = Real.cos (x*(2*π)) := by
    simp [e,Complex.exp_re]
  rw [he]
  apply le_trans _ (Real.one_sub_sq_div_two_le_cos (x:=x*(2*π)))
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  nlinarith

theorem low_on_arc {s : ℝ} {w j : ℕ} (hN : 20≤N) (hj : j ∈ arc N p s w) :
    low 1 p s w j = 1 ∧ 19/5 ≤ low 2 p s w j ∧ 196/25 ≤ low 3 p s w j := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  let x := (w:ℝ)*((j+s)/p)-k
  have hc : 9/10 ≤ (e x).re := low_cos hN hk
  have he (n : ℕ) : low n p s w j=mass n x 0 := by
    unfold low
    rw [← mass_period _ _ _ (-k),Int.cast_neg]
    congr 2
    unfold loc
    push_cast
    ring
  obtain ⟨h₁,h₂,h₃⟩ := low_values x
  rw [he 1, he 2, he 3,h₁,h₂,h₃]
  exact ⟨rfl,by linarith,by nlinarith⟩

end GB18.Harmonic
