import PinRows
import Mathlib.Tactic.IntervalCases
noncomputable section
namespace GB18.Harmonic
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {N p M K H : ℕ}

variable {a b c d : ℤ}

theorem small_minor (hM : 4 ≤ M) (hp : M^2 ≤ p)
    (ha : |a| ≤ 2) (hb : |b| < M) (hc : |c| < M) (hd : |d| < M)
    (he : (a:ZMod p)*b = (c:ZMod p)*d) : |a| * |b| = |c| * |d| := by
  have hv : (p:ℤ) ∣ a*b-c*d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr he
  have hu : |a*b-c*d| < (p:ℤ) := by
    apply lt_of_le_of_lt (abs_sub _ _)
    simp only [abs_mul]
    have h₁ := mul_le_mul ha (show |b| ≤ (M:ℤ)-1 by omega) (abs_nonneg _) (by decide)
    have h₂ := mul_le_mul (show |c| ≤ (M:ℤ)-1 by omega) (show |d| ≤ (M:ℤ)-1 by omega)
      (abs_nonneg _) (by omega)
    have hp' : (M:ℤ)^2 ≤ p := by exact_mod_cast hp
    linarith
  have h₀ : a*b-c*d=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv
    (by rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg p)]
        exact hu)
  rw [← abs_mul, ← abs_mul, sub_eq_zero.mp h₀]

theorem small_ratio {x y z e f r s t u : ℤ}
    (hx : 0≤x) (hy : 0≤y) (hz : 1≤z) (he : 1≤e) (hf : 1≤f)
    (hz' : z≤2) (he' : e≤2) (hf' : f≤2)
    (h₁ : z*e=x*r) (h₂ : z*f=y*s)
    (h₃ : e*y=x*t) (h₄ : f*x=y*u) :
    (x=y ∨ y=z ∨ z=x) ∧ (z=1 → e=1 → f=1 → x=y ∧ y=z ∧ z=x) := by
  have hx₁ : 1≤x := by
    by_contra! h
    rw [show x=0 by omega] at h₁
    nlinarith
  have hy₁ : 1≤y := by
    by_contra! h
    rw [show y=0 by omega] at h₂
    nlinarith
  have hr : 1≤r := by nlinarith
  have hs : 1≤s := by nlinarith
  have hx₄ : x≤4 := by nlinarith
  have hy₄ : y≤4 := by nlinarith
  interval_cases z <;> interval_cases x <;> interval_cases y <;> omega

end GB18.Harmonic
