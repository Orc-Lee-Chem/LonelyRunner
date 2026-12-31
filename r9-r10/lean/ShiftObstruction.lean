import ShiftRound

/-! A second use of a finer mesh excludes non-unit short characters.
No enumeration of resonances is needed. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
variable {U V Z R X Y a b : ℝ}

def probeCenter (a b R : ℝ) :=
  if 0 ≤ a then R/|b| - 1/400 else -(R/|b| - 1/400)

theorem probe_x (hb : 0 < |b|) (hr : |b| /400 ≤ R)
    (hx : |X-probeCenter a b R| ≤ 1/400) :
    |b*X| ≤ R ∧ |a*X-|a| * (R/|b|-1/400)| ≤ |a| /400 := by
  have ht : 1/400 ≤ R/|b| := (le_div_iff₀ hb).mpr (by linarith only [hr])
  have hh : |probeCenter a b R| = R/|b|-1/400 := by
    unfold probeCenter
    split <;> simp only [abs_neg,abs_of_nonneg (sub_nonneg.mpr ht)]
  have ha : a*probeCenter a b R = |a| * (R/|b|-1/400) := by
    unfold probeCenter
    split
    · rw [abs_of_nonneg ‹0 ≤ a›]
    · rw [abs_of_neg (lt_of_not_ge ‹¬0 ≤ a›)]
      ring
  constructor
  · rw [abs_mul,mul_comm]
    apply (le_div_iff₀ hb).mp
    linarith only [hx,hh,abs_add_le (X-probeCenter a b R) (probeCenter a b R),
      show |X-probeCenter a b R + probeCenter a b R| = |X| by rw [sub_add_cancel]]
  · rw [← ha,← mul_sub,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg a)]

theorem probe_y (hb : 0 < |b|) (hr : (|a|+1)/400 ≤ R)
    (ha : |a*X-|a| * (R/|b|-1/400)| ≤ |a| /400)
    (hy : |Y-((|a|+|b|)*R/|b|-(2*|a|+1)/400)| ≤ 1/400)
    (hl : 1/10 < (|a|+|b|)*R-2*|b| * (|a|+1)/400) (hu : (|a|+|b|)*R < 9/10) :
    |Y-a*X| ≤ R ∧ 1/10 < |b*Y| ∧ |b*Y| < 9/10 := by
  have he : (|a|+|b|)*R/|b| = |a| * (R/|b|)+R := by field_simp
  rw [abs_le] at ha hy
  refine ⟨abs_le.mpr ?_,?_⟩
  · constructor <;> linarith only [ha.1,ha.2,hy.1,hy.2,he,hr]
  have hd : |b| * ((|a|+|b|)*R/|b|) = (|a|+|b|)*R := by field_simp
  have h₁ := mul_le_mul_of_nonneg_left hy.1 hb.le
  have h₂ := mul_le_mul_of_nonneg_left hy.2 hb.le
  have hx : 1/10 < |b| * Y := by linarith only [hd,h₁,hl]
  have hY : 0 < Y := pos_of_mul_pos_right (show 0 < |b| * Y by linarith only [hx]) hb.le
  rw [abs_mul,abs_of_pos hY]
  exact ⟨hx,by linarith only [hd,h₂,hu,mul_nonneg hb.le (abs_nonneg a)]⟩

theorem miss_integer {r : ℝ} (hl : 1/10 < |r|) (hu : |r| < 9/10) (k : ℤ) :
    ¬ |r-k| ≤ 1/10 := by
  intro h
  have hh : |(k:ℝ)| < 1 := by
    rw [abs_lt] at hu ⊢
    rw [abs_le] at h
    constructor <;> linarith
  have hi : |k| < 1 := by exact_mod_cast hh
  rw [abs_lt] at hi
  obtain rfl : k=0 := by omega
  simp only [Int.cast_zero,sub_zero,not_le.mpr hl] at h

theorem probe_contradiction {A B l : ℤ} (hg : gridApprox U Z (1/400))
    (hs : smallLift U V Z R) (he : Z-l = A*U+B*V)
    (hb : 0 < |(B:ℝ)|) (hr : |(B:ℝ)| /400 ≤ R) (hr' : (|(A:ℝ)|+1)/400 ≤ R)
    (hl : 1/10 < (|(A:ℝ)|+|(B:ℝ)|)*R-2*|(B:ℝ)| * (|(A:ℝ)|+1)/400)
    (hu : (|(A:ℝ)|+|(B:ℝ)|)*R < 9/10) : False := by
  obtain ⟨k,m,n,hx,hy⟩ := hg (probeCenter A B R) ((|(A:ℝ)|+|(B:ℝ)|)*R/|(B:ℝ)|-(2*|(A:ℝ)|+1)/400)
  obtain ⟨hx',ha⟩ := probe_x hb hr hx
  obtain ⟨hy',hl',hu'⟩ := probe_y hb hr' ha hy hl hu
  obtain ⟨t,ht⟩ := hs (B*k) (B*m) (n-A*m-k*l)
    (by push_cast;rw [show (B:ℝ)*k*U-B*m=B*(k*U-m) by ring];exact hx')
    (by
      push_cast
      rw [show (B:ℝ)*k*V-(n-A*m-k*l)=k*Z-n-A*(k*U-m) by linear_combination -(k:ℝ)*he]
      exact hy')
  apply miss_integer hl' hu' (t-B*n)
  rw [show (B:ℝ)*(k*Z-n)-((t-B*n:ℤ):ℝ) = ((B*k:ℤ):ℝ)*Z-t by push_cast;ring]
  exact ht

theorem probe_ge_four {A B l : ℤ} (hg : gridApprox U Z (1/400))
    (hs : smallLift U V Z (3/80)) (he : Z-l = A*U+B*V)
    (hb : 0 < |B|) (h₁ : 4 ≤ |A|+|B|) (h₂ : |A|+|B| ≤ 8) : False := by
  have hb' : 0 < |(B:ℝ)| := by exact_mod_cast hb
  have h₁' : 4 ≤ |(A:ℝ)|+|(B:ℝ)| := by exact_mod_cast h₁
  have h₂' : |(A:ℝ)|+|(B:ℝ)| ≤ 8 := by exact_mod_cast h₂
  apply probe_contradiction hg hs he hb'
  · linarith only [h₂',abs_nonneg (A:ℝ)]
  · linarith only [h₂',hb']
  · linarith only [sq_nonneg (|(A:ℝ)|+1-|(B:ℝ)|),h₁',
      mul_nonneg (sub_nonneg.mpr h₁') (sub_nonneg.mpr h₂')]
  · linarith only [h₂']

theorem probe_three {A B l : ℤ} (hg : gridApprox U Z (1/400))
    (hs : smallLift U V Z (2/45)) (he : Z-l = A*U+B*V)
    (hb : 0 < |B|) (h : |A|+|B| = 3) : False := by
  have hb' : 0 < |(B:ℝ)| := by exact_mod_cast hb
  have h' : |(A:ℝ)|+|(B:ℝ)| = 3 := by exact_mod_cast h
  apply probe_contradiction hg hs he hb'
  · linarith only [h',abs_nonneg (A:ℝ)]
  · linarith only [h',hb']
  · linarith only [sq_nonneg (|(A:ℝ)|+1-|(B:ℝ)|),h',
      congrArg (fun x : ℝ => x^2) h']
  · linarith only [h']

end GB18.Mesh
