import ShiftLinear
import ShiftObstruction

/-! The large-denominator outside estimate apart from the unit triangle.
The modulus need only be positive. Coefficients are signed integers.
No numerical Fourier table is needed. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 1100000
variable {p u v z : ℕ} {A B l : ℤ}

theorem short_form_mod (hp : 0<p)
    (he : (z:ℝ)/p-l = A*((u:ℝ)/p)+B*((v:ℝ)/p)) :
    (p:ℤ) ∣ A*(u:ℤ)+B*(v:ℤ)-z := by
  refine ⟨-l,?_⟩
  have h : (A:ℝ)*u+B*v-z=(p:ℝ)*(-l) := by
    field_simp at he
    linarith only [he]
  exact_mod_cast h

theorem cross_nonzero (huz : free2 p 400 u z) (hvz : free2 p 400 v z)
    (hs : |A|+|B| ≤ 8) (he : (p:ℤ) ∣ A*(u:ℤ)+B*(v:ℤ)-z) :
    0 < |A| ∧ 0 < |B| := by
  have ha : |A| < (400:ℕ) := by have := abs_nonneg B; omega
  have hb : |B| < (400:ℕ) := by have := abs_nonneg A; omega
  constructor
  · apply abs_pos.mpr
    intro h
    have := (hvz B (-1) hb (by decide) (by simpa [h,sub_eq_add_neg] using he)).2
    omega
  · apply abs_pos.mpr
    intro h
    have := (huz A (-1) ha (by decide) (by simpa [h,sub_eq_add_neg] using he)).2
    omega

theorem increase_band (huz : free2 p 400 u z) (hs : |A|+|B| = 3)
    (hb : 0 < |B|) (he : (p:ℤ) ∣ A*(u:ℤ)+B*(v:ℤ)-z) :
    free2 p 108 u v := by
  intro x y hx hy hd
  have h₁ : |B*x-A*y| < (400:ℕ) := by
    have h₂ := mul_le_mul_of_nonneg_left (show |x| ≤ 107 by omega) (abs_nonneg B)
    have h₃ := mul_le_mul_of_nonneg_left (show |y| ≤ 107 by omega) (abs_nonneg A)
    have h₄ := abs_sub (B*x) (A*y)
    rw [abs_mul,abs_mul] at h₄
    omega
  have hh : (p:ℤ) ∣ (B*x-A*y)*(u:ℤ)+y*z := by
    convert dvd_sub (dvd_mul_of_dvd_right hd B) (dvd_mul_of_dvd_right he y) using 1
    ring
  obtain ⟨h,rfl⟩ := huz (B*x-A*y) y h₁ (by omega) hh
  simp only [mul_zero,sub_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_left (abs_pos.mp hb),rfl⟩

theorem large_or_unit_general (hp : 0 < p)
    (huz : free2 p 400 u z) (hvz : free2 p 400 v z) (huv : free2 p 80 u v) (s : ℝ) :
    1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card ∨
      ∃ a b : ℤ, |a|=1 ∧ |b|=1 ∧ (p:ℤ) ∣ a*(u:ℤ)+b*(v:ℤ)-z := by
  by_cases hc : 1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card
  · exact Or.inl hc
  right
  have hs : smallLift ((u:ℝ)/p) ((v:ℝ)/p) ((z:ℝ)/p) (3/80) :=
    smallLift_of_count (K:=5) hp (by decide) (by decide) huv (by norm_num) (by norm_num)
      (le_of_not_gt hc)
  have hg : gridApprox ((u:ℝ)/p) ((v:ℝ)/p) (1/80) := by
    simpa using gridApprox_of_pair hp (by decide) huv
  have hg' : gridApprox ((u:ℝ)/p) ((z:ℝ)/p) (1/400) := by
    simpa using gridApprox_of_pair hp (by decide) huz
  obtain ⟨a,b,k,h₀,he⟩ := short_form hg hs
  have hd := short_form_mod hp he
  obtain ⟨ha,hb⟩ := cross_nonzero huz hvz h₀ hd
  have h₁ : |a|+|b| ≤ 3 := by
    by_contra! hn
    exact probe_ge_four hg' hs he hb (by omega) h₀
  by_cases h₂ : |a|+|b| = 3
  · have ht : smallLift ((u:ℝ)/p) ((v:ℝ)/p) ((z:ℝ)/p) (2/45) :=
      smallLift_of_count (K:=6) hp (by decide) (by decide) (increase_band huz h₂ hb hd)
        (by norm_num) (by norm_num) (le_of_not_gt hc)
    exact False.elim (probe_three hg' ht he hb h₂)
  exact ⟨a,b,by omega,by omega,hd⟩

theorem large_or_unit (hp : 0 < p) (_hu : 0 < u) (_hv : 0 < v) (_hz : 0 < z)
    (huz : free2 p 400 u z) (hvz : free2 p 400 v z) (huv : free2 p 80 u v) (s : ℝ) :
    1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card ∨
      ∃ a b : ℤ, |a|=1 ∧ |b|=1 ∧ (p:ℤ) ∣ a*(u:ℤ)+b*(v:ℤ)-z :=
  large_or_unit_general hp huz hvz huv s

end GB18.Mesh
