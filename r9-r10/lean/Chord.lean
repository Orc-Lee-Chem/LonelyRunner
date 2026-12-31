import FibreEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Rational lower estimates for sampled Fejér masses. -/
noncomputable section
namespace GB18.Band
open Finset GB18.Mesh Complex
open scoped Real ComplexConjugate
set_option maxHeartbeats 850000

theorem amp_mul (z w : ℂ) : amp (z*w) = amp z*amp w := by
  simp only [amp,mul_re,mul_im]
  ring

theorem amp_value (z : ℂ) : amp z = (z*conj z).re := by
  simp only [amp,mul_re,conj_re,conj_im]
  ring

theorem e_real (x : ℝ) : (e x).re = Real.cos (2*π*x) := by
  have he : e x = Complex.exp (((2*π*x:ℝ):ℂ)*I) := by
    unfold e
    push_cast
    ring_nf
  rw [he,Complex.exp_ofReal_mul_I,add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im]
  simp

theorem e_amp (x : ℝ) : amp (e x-1) = 4*Real.sin (π*x)^2 := by
  have h₀ : amp (e x) = 1 := by rw [amp_value,e_mul_conj,sub_self,e_zero,one_re]
  have h₁ := Real.cos_two_mul (π*x)
  have h₂ := Real.sin_sq_add_cos_sq (π*x)
  rw [← mul_assoc,← e_real] at h₁
  unfold amp at *
  simp only [sub_re,one_re,sub_im,one_im]
  linarith

theorem mass_sine (M : ℕ) (x : ℝ) :
    GB18.Mesh.C M x x * Real.sin (π*x)^2 = Real.sin (π*((M:ℝ)*x))^2 := by
  have h := congrArg amp (D_geom M x)
  rw [amp_mul,e_amp,e_amp,amp_value] at h
  unfold GB18.Mesh.C
  linarith

def folded (r : ℝ) := min r |1-r|

def lower (r : ℝ) :=
  if r=0 then (1:ℝ) else
  if folded r ≤ 1/4 then (folded r*(1-(22/7*folded r)^2/6)/r)^2
  else ((1-(22/7*(1/2-folded r))^2/2)/(22/7*r))^2

theorem folded_mem {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 3/2) :
    0 ≤ folded r ∧ folded r ≤ 1/2 := by
  unfold folded
  constructor
  · exact le_min hr (abs_nonneg _)
  · by_cases h : r ≤ 1/2
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem sin_sq_abs (r : ℝ) : Real.sin (π*|r|)^2 = Real.sin (π*r)^2 := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,Real.sin_neg,neg_sq]

theorem sin_folded (r : ℝ) : Real.sin (π*folded r)^2 = Real.sin (π*r)^2 := by
  unfold folded
  rcases le_total r |1-r| with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,sin_sq_abs,mul_sub,mul_one,Real.sin_pi_sub]

theorem pi_upper : π ≤ 22/7 := by linarith [Real.pi_lt_d4]

theorem lower_short {a r : ℝ} (ha : 0 ≤ a) (ht : a ≤ 1/4) (hr : 0 < r) :
    (a*(1-(22/7*a)^2/6)/r)^2*(π*r)^2 ≤ Real.sin (π*a)^2 := by
  have hq : (π*a)^2 ≤ (22/7*a)^2 := by
    gcongr; exact pi_upper
  have hg : 0 ≤ 1-(22/7*a)^2/6 := by nlinarith
  have hl := Real.sin_ge_sub_cube (show 0 ≤ π*a by positivity)
  have he : π*a*(1-(22/7*a)^2/6) ≤ Real.sin (π*a) := by
    linarith only [hl,mul_le_mul_of_nonneg_left hq (show 0 ≤ π*a by positivity)]
  have he' := pow_le_pow_left₀ (show 0 ≤ π*a*(1-(22/7*a)^2/6) by positivity) he 2
  field_simp
  rw [mul_comm a π]
  linarith only [he']

theorem lower_long {a r : ℝ} (ha : 1/4 < a) (ht : a ≤ 1/2) (hr : 0 < r) :
    ((1-(22/7*(1/2-a))^2/2)/(22/7*r))^2*(π*r)^2 ≤ Real.sin (π*a)^2 := by
  have hn : 0 ≤ 1/2-a := by linarith
  have hq : (π*(1/2-a))^2 ≤ (22/7*(1/2-a))^2 := by gcongr; exact pi_upper
  have hg : 0 ≤ 1-(22/7*(1/2-a))^2/2 := by nlinarith
  have hh : 1-(π*(1/2-a))^2/2 ≤ Real.sin (π*a) := by
    rw [show π*a = π/2-π*(1/2-a) by ring,Real.sin_pi_div_two_sub]
    exact Real.one_sub_sq_div_two_le_cos
  have he : π*(1-(22/7*(1/2-a))^2/2) ≤ 22/7*Real.sin (π*a) := by
    linarith only [hh,hq,mul_le_mul_of_nonneg_right pi_upper hg]
  have he' := pow_le_pow_left₀ (show 0 ≤ π*(1-(22/7*(1/2-a))^2/2) by positivity) he 2
  field_simp
  rw [mul_comm a π]
  linarith only [he']

theorem lower_mass (x : ℝ) (hx : |20*x| ≤ 3/2) :
    lower |20*x| ≤ GB18.Mesh.C 20 x x / 400 := by
  by_cases h : |20*x| = 0
  · have hx' : x=0 := by simpa using h
    rw [hx']
    have hh := D_int 20 0
    norm_num at hh
    norm_num [lower,GB18.Mesh.C,hh]
  have hr := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
  obtain ⟨ha,ht⟩ := folded_mem hr.le hx
  have hs : lower |20*x| * (π*|20*x|)^2 ≤ Real.sin (π*folded |20*x|)^2 := by
    unfold lower
    simp only [h,↓reduceIte]
    split
    · exact lower_short ha (by assumption) hr
    · exact lower_long (by linarith) ht hr
  rw [sin_folded,sin_sq_abs] at hs
  have hg := mass_sine 20 x
  norm_num only [Nat.cast_ofNat] at hg
  rw [← hg] at hs
  have hh := mul_le_mul_of_nonneg_left (Real.sin_sq_le_sq (x:=π*x)) (C_nonneg 20 x)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < π*|20*x| by positivity))
  rw [mul_pow,sq_abs] at hs ⊢
  linarith only [hs,hh]

end GB18.Band

