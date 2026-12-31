import ScaledShift

/-! Detect non-unit resonance by a second lattice approximation. The
normalised coordinates are divided by t; only integer periods are unscaled. -/
noncomputable section
namespace GB18.GeneralArc
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1300000
variable {U V Z R t : ℝ}

theorem scaled_miss {r : ℝ} (ht : 0<t) (ht' : t ≤ 1)
    (hl : 1/10 < |r|) (hu : |r| < 9/10) (k : ℤ) : ¬ |t*r-k| ≤ t/10 := by
  intro h
  have hi : |t*r| < 9/10 := by
    rw [abs_mul,abs_of_pos ht]
    linarith only [mul_le_mul_of_nonneg_right ht' (abs_nonneg r),hu]
  have hh : |(k:ℝ)| < 1 := by
    rw [abs_lt] at hi ⊢
    rw [abs_le] at h
    constructor <;> linarith only [hi.1,hi.2,h.1,h.2,ht']
  have hd : |k| < 1 := by exact_mod_cast hh
  rw [abs_lt] at hd
  obtain rfl : k=0 := by omega
  rw [Int.cast_zero,sub_zero,abs_mul,abs_of_pos ht] at h
  linarith only [h,mul_lt_mul_of_pos_left hl ht]

theorem scaled_probe {A B l : ℤ} (ht : 0<t) (ht' : t ≤ 1)
    (hg : gridApprox U Z (t/400)) (hs : narrow U V Z (t*R) (t/10))
    (he : Z-l = A*U+B*V)
    (hb : 0 < |(B:ℝ)|) (hr : |(B:ℝ)| /400 ≤ R) (hr' : (|(A:ℝ)|+1)/400 ≤ R)
    (hl : 1/10 < (|(A:ℝ)|+|(B:ℝ)|)*R-2*|(B:ℝ)| * (|(A:ℝ)|+1)/400)
    (hu : (|(A:ℝ)|+|(B:ℝ)|)*R < 9/10) : False := by
  let X := probeCenter A B R
  let Y := (|(A:ℝ)|+|(B:ℝ)|)*R/|(B:ℝ)|-(2*|(A:ℝ)|+1)/400
  obtain ⟨k,m,n,hx,hy⟩ := hg (t*X) (t*Y)
  have aux (x z : ℝ) (h : |x-t*z| ≤ t/400) : |x/t-z| ≤ 1/400 := by
    rw [show x/t-z=(x-t*z)/t by field_simp,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith only [h]
  obtain ⟨hx',ha⟩ := probe_x hb hr (aux _ X hx)
  obtain ⟨hy',hl',hu'⟩ := probe_y hb hr' ha (aux _ Y hy) hl hu
  have lift (x y : ℝ) (h : |x| ≤ R) (he : y=t*x) : |y| ≤ t*R := by
    rw [he,abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left h ht.le
  obtain ⟨w,hw⟩ := hs (B*k) (B*m) (n-A*m-k*l)
    (lift _ _ hx' (by push_cast;field_simp))
    (lift _ _ hy' (by
      push_cast
      field_simp
      linear_combination -(k:ℝ)*he))
  apply scaled_miss ht ht' hl' hu' (w-B*n)
  rw [show t*((B:ℝ)*((k*Z-n)/t))-((w-B*n:ℤ):ℝ) = ((B*k:ℤ):ℝ)*Z-w by
    push_cast; field_simp; ring]
  exact hw

theorem probe_ge_four {A B l : ℤ} (ht : 0<t) (ht' : t ≤ 1)
    (hg : gridApprox U Z (t/400))
    (hs : narrow U V Z (t*(3/80)) (t/10)) (he : Z-l = A*U+B*V)
    (hb : 0 < |B|) (h₁ : 4 ≤ |A|+|B|) (h₂ : |A|+|B| ≤ 8) : False := by
  have hb' : 0 < |(B:ℝ)| := by exact_mod_cast hb
  have h₁' : 4 ≤ |(A:ℝ)|+|(B:ℝ)| := by exact_mod_cast h₁
  have h₂' : |(A:ℝ)|+|(B:ℝ)| ≤ 8 := by exact_mod_cast h₂
  apply scaled_probe ht ht' hg hs he hb'
  · linarith only [h₂',abs_nonneg (A:ℝ)]
  · linarith only [h₂',hb']
  · linarith only [sq_nonneg (|(A:ℝ)|+1-|(B:ℝ)|),h₁',
      mul_nonneg (sub_nonneg.mpr h₁') (sub_nonneg.mpr h₂')]
  · linarith only [h₂']

theorem probe_three {A B l : ℤ} (ht : 0<t) (ht' : t ≤ 1)
    (hg : gridApprox U Z (t/400))
    (hs : narrow U V Z (t*(1/24)) (t/10)) (he : Z-l = A*U+B*V)
    (hb : 0 < |B|) (h : |A|+|B| = 3) : False := by
  have hb' : 0 < |(B:ℝ)| := by exact_mod_cast hb
  have h' : |(A:ℝ)|+|(B:ℝ)| = 3 := by exact_mod_cast h
  apply scaled_probe ht ht' hg hs he hb'
  · linarith only [h',abs_nonneg (A:ℝ)]
  · linarith only [h',hb']
  · linarith only [sq_nonneg (|(A:ℝ)|+1-|(B:ℝ)|),h',
      congrArg (fun x : ℝ => x^2) h']
  · linarith only [h']

end GB18.GeneralArc
