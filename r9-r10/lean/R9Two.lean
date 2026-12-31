import R9Band

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- For frequencies differing by a factor at least two, a two-step
construction retains the entire phase length. The shifts are unrelated. -/
theorem two_slice (c d u v X Y r a : ℝ)
    (hr : r = 5/49) (ha : a = 35/49)
    (hc : 0 < c) (hd : 2*c ≤ d) (hwide : 60/49 ≤ c*(Y-X)) :
    ∃ A B : ℝ, X ≤ A ∧ B ≤ Y ∧ d*(B-A) = 30/49 ∧
      Band r c u A B ∧ Band r d v A B := by
  have hnr : 0 ≤ r := by linarith
  have hna : 0 ≤ a := by linarith
  have heq : a-r = 30/49 := by linarith
  have hd' : 0 < d := by linarith
  by_cases h : Slice r c u X Y a
  · obtain ⟨U,V,hU,hV,hUV,hb⟩ := h
    have hpos : 0 ≤ V-U := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c*(V-U)) hc
    have hwd : 2*a ≤ d*(V-U) := by
      linarith only [hUV,mul_le_mul_of_nonneg_right hd hpos]
    obtain ⟨A,B,hA,hB,he,hb'⟩ := half_slice r d v U V a hd' hwd
      (by linarith) hnr hna
    exact ⟨A,B,hU.trans hA,hB.trans hV,he.trans heq,band_inside hb hA hB,hb'⟩
  obtain ⟨n,h₀,h₁⟩ := pinned r c u X Y a hc (by linarith) (by linarith) h
  let P := ((n : ℝ)-r-u)/c
  let Q := ((n : ℝ)+r-u)/c
  have hP : c*P = (n : ℝ)-r-u := by unfold P; field_simp
  have hQ : c*Q = (n : ℝ)+r-u := by unfold Q; field_simp
  have hPX : 15/49 < c*(P-X) := by linarith only [hP,h₀,hwide,ha,hr]
  have hYQ : 15/49 < c*(Y-Q) := by linarith only [hQ,h₁,hwide,ha,hr]
  have hXP : X < P := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith
  have hQY : Q < Y := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith
  have hPQ : P ≤ Q := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith
  have hb₀ : Band r c u X P := by
    apply gap_band _ _ _ _ _ (n-1) hc <;> push_cast <;> linarith
  have hb₁ : Band r c u Q Y := by
    apply gap_band _ _ _ _ _ n hc <;> linarith
  by_cases hL : Slice r d v X P (a-r)
  · obtain ⟨A,B,hA,hB,he,hb⟩ := hL
    exact ⟨A,B,hA,hB.trans (hPQ.trans hQY.le),he.trans heq,band_inside hb₀ hA hB,hb⟩
  by_cases hR : Slice r d v Q Y (a-r)
  · obtain ⟨A,B,hA,hB,he,hb⟩ := hR
    exact ⟨A,B,(hXP.le.trans hPQ).trans hA,hB,he.trans heq,band_inside hb₁ hA hB,hb⟩
  have hwl : a-r ≤ d*(P-X) := by
    linarith only [ha,hr,hPX,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hXP.le)]
  have hwr : a-r ≤ d*(Y-Q) := by
    linarith only [ha,hr,hYQ,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hQY.le)]
  obtain ⟨l,hl₀,hl₁⟩ := pinned r d v X P (a-r) hd' hwl (by linarith) hL
  obtain ⟨k,hk₀,hk₁⟩ := pinned r d v Q Y (a-r) hd' hwr (by linarith) hR
  have hlow : (1 : ℝ) < (k : ℝ)-l := by
    have hxy := (hXP.le.trans hPQ).trans hQY.le
    linarith only [hl₁,hk₀,ha,hr,hwide,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hxy)]
  have hratio : 5*(Q-P) ≤ (P-X)+(Y-Q) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hP,hQ,hwide,hr]
  have hupp : (k : ℝ)-l < 2 := by
    linarith only [hl₀,hl₁,hk₀,hk₁,ha,hr,mul_le_mul_of_nonneg_left hratio hd'.le]
  have hlI : (1 : ℤ) < k-l := by exact_mod_cast hlow
  have huI : k-l < (2 : ℤ) := by exact_mod_cast hupp
  omega

#print axioms two_slice
end R9Corank
