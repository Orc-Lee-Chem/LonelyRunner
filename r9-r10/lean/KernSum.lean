import EchoMode
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace GB18.Wide
open Finset GB18.Mesh
open scoped Classical Real ComplexConjugate
set_option maxHeartbeats 1900000
variable {N H p : ℕ}


theorem square_differences (H : ℕ) :
    (∑ j ∈ range H, ∑ k ∈ range H, ((j:ℝ)-k)^2) = (H:ℝ)^2*(H^2-1)/6 := by
  have h₁ (m : ℕ) : ∑ j ∈ range m, (j:ℝ) = (m:ℝ)*(m-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      ring
  have h₂ (m : ℕ) : ∑ j ∈ range m, (j:ℝ)^2 = (m:ℝ)*(m-1)*(2*m-1)/6 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      ring
  have hs (j : ℕ) : ∑ k ∈ range H, ((j:ℝ)-k)^2 =
      (H:ℝ)*(j:ℝ)^2 - 2*j*((H:ℝ)*(H-1)/2) + (H:ℝ)*(H-1)*(2*H-1)/6 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      card_range,← mul_sum,h₁,h₂]
  simp only [hs,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  rw [← mul_sum,← sum_mul,← mul_sum,h₁,h₂]
  ring

theorem wide_mass (H : ℕ) (x : ℝ) :
    mass H x 0 = ∑ j ∈ range H, ∑ k ∈ range H, Real.cos (((j:ℝ)-k)*x*(2*π)) := by
  simp only [mass,node,Nat.cast_zero,zero_div,sub_zero,C,D,map_sum,sum_mul,mul_sum,
    Complex.re_sum,e_mul_conj]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [← sub_mul]
  simp [e,Complex.exp_re]
  rw [show (k:ℝ)-j = -((j:ℝ)-k) by ring,neg_mul,neg_mul,Real.cos_neg]

theorem wide_cos {x : ℝ} (hn : 0<N) (hx : |x| ≤ 1/(N:ℝ)) (t : ℝ) :
    (N:ℝ)^2-20*t^2 ≤ (N:ℝ)^2*Real.cos (t*x*(2*π)) := by
  have h₁ : |(N:ℝ)*x| ≤ 1 := by
    rw [abs_mul,abs_of_pos (show 0<(N:ℝ) by positivity),mul_comm]
    exact (le_div_iff₀ (by positivity : 0<(N:ℝ))).mp hx
  have h₂ : |2*π*((N:ℝ)*x)| ≤ 63/10 := by
    rw [abs_mul,abs_of_pos (show 0<2*π by positivity)]
    have h := mul_le_mul_of_nonneg_left h₁ (show 0≤2*π by positivity)
    linarith only [h,Real.pi_lt_d2]
  obtain ⟨hl,hu⟩ := abs_le.mp h₂
  have h₃ : (2*π*((N:ℝ)*x))^2 ≤ 40 := by nlinarith
  have h₄ := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=t*x*(2*π)))
    (sq_nonneg (N:ℝ))
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (sq_nonneg t)]

theorem wide_mass_lower {x : ℝ} (hn : 0<N) (hx : |x| ≤ 1/(N:ℝ)) (H : ℕ) :
    (H:ℝ)^2*(N:ℝ)^2-(10/3)*(H:ℝ)^2*(H^2-1) ≤ (N:ℝ)^2*mass H x 0 := by
  have h := sum_le_sum (s:=range H) (fun j _ =>
    sum_le_sum (s:=range H) (fun k _ => wide_cos hn hx ((j:ℝ)-k)))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum] at h
  rw [square_differences] at h
  rw [wide_mass]
  linarith only [h]

end GB18.Wide
